/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap22.Proposition_22_14
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap25.Proposition_25_12

open scoped InnerProductSpace SetValuedOperator

universe u

namespace ERealFunction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Example 25.13: if `f` is proper, then its subdifferential `∂ f` is `3*`
monotone. -/
theorem subdifferential_isThreeStarMonotone
    {f : H → EReal} (hf : IsProper f) :
    (∂ f).IsThreeStarMonotone :=
  ((subdifferential_isCyclicallyMonotone hf).isNCyclicallyMonotone
    (by decide)).isThreeStarMonotone

end ERealFunction
