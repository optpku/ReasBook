/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_23

universe u

namespace ERealFunction

section Conjugation

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Proof sketch: unfold `conjugate`, rewrite `conjugate f (-u)` as the supremum of
-- `x ↦ ⟪x, -u⟫ - f x`, replace `x` by `-x`, and use the evenness of `f`.
/-- Proposition 13.21: the conjugate of an even extended-real-valued function on a real
inner-product space is even. -/
theorem conjugate_even (f : H → EReal) (hf : Function.Even f) :
    Function.Even f∗ := by
  have hreverse : fᵛ = f := by
    ext x
    simpa [Function.Even] using hf x
  have hconj : (f∗)ᵛ = f∗ := by
    calc
      (f∗)ᵛ = (fᵛ)∗ := by
        simpa using (conjugate_precompose_neg f).symm
      _ = f∗ := by rw [hreverse]
  rw [Function.Even]
  intro u
  simpa using congrFun hconj u

end Conjugation

end ERealFunction
