/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_29
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_33
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_5

open scoped InnerProductSpace

universe u

namespace ERealFunction

noncomputable section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- Proposition 27.1 (1): for `f ∈ Γ₀(H)`, the minimizers of `f` are exactly the zeros of its
subdifferential. -/
recall argmin_eq_zeros_subdifferential

/- Proposition 27.1 (2): for `f ∈ Γ₀(H)`, the minimizers of `f` are exactly the
subdifferential of the Fenchel conjugate `f*` at `0`. -/
recall argmin_eq_subdifferential_gammaZeroConjugate_zero

/- Proposition 27.1 (3): for `f ∈ Γ₀(H)`, the fixed points of its proximity operator are exactly
the minimizers of `f`. -/
recall fixedPoints_proximityOperator_eq_argmin_of_mem_gammaZero

/- Proposition 27.1 (4): the canonical owner theorem already identifies the zeros of the
proximity operator of `f*` with the minimizers of `f`; this is the same mathematical content as
the textbook clause `Argmin f = zeros(Prox_{f*})`. -/
recall conjugateProximityOperator_zeroSet_eq_argmin_of_mem_gammaZero

end

end ERealFunction
