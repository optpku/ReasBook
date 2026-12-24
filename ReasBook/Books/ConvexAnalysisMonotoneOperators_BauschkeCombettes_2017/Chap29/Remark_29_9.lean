/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Proposition_3_20

universe u

open scoped InnerProductSpace

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Remark 29.9: in the setting of Proposition 29.8, the hypothesis
`(⋂ n : ℕ, C n).Nonempty` holds if `C 0` is bounded. -/
theorem nonempty_iInter_of_nonempty_isBounded_zero_isClosed_convex_of_succ_subset
    (C : ℕ → Set H) (h_nonempty : ∀ n, (C n).Nonempty)
    (h_bounded_zero : Bornology.IsBounded (C 0)) (h_closed : ∀ n, IsClosed (C n))
    (h_convex : ∀ n, Convex ℝ (C n)) (h_succ : ∀ n, C (n + 1) ⊆ C n) :
    (⋂ n : ℕ, C n).Nonempty := by
  have h_anti : Antitone C := antitone_nat_of_succ_le h_succ
  exact
    nonempty_iInter_of_nonempty_bounded_isClosed_convex C h_nonempty
      (fun n ↦ h_bounded_zero.subset (h_anti (Nat.zero_le n))) h_closed h_convex h_anti

end
