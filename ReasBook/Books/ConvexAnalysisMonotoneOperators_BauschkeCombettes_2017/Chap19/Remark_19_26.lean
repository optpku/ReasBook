/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap19.Proposition_19_25

universe u v

namespace ERealFunction

variable {H : Type u} {G : Type v}
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/- Remark 19.26 is exactly the companion theorem already established in
`Proposition_19_25`. -/
#check mem_argmin_of_isSaddlePointOn_lagrangian_inequalityConstraintPerturbation

end ERealFunction
