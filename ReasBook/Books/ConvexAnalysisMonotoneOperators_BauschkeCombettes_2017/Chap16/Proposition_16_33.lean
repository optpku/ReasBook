/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Corollary_16_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Theorem_16_3

open scoped InnerProductSpace

universe u

namespace ERealFunction

section SubdifferentialConjugation

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proposition 16.33: for `f ∈ Γ₀(H)`, the set of minimizers of `f` coincides with the
subdifferential of its Fenchel conjugate at `0`, represented here by `f∗[hf]`. -/
theorem argmin_eq_subdifferential_gammaZeroConjugate_zero
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) :
    Argmin f.asEReal = (∂ (f∗[hf])) 0 := by
  ext x
  rw [argmin_eq_zeros_subdifferential, SetValuedOperator.mem_zeros_iff]
  rw [← inverse_subdifferential_eq_subdifferential_gammaZeroConjugate f hf]
  exact (SetValuedOperator.mem_inverse_iff (∂ f) 0 x).symm

end SubdifferentialConjugation

end ERealFunction
