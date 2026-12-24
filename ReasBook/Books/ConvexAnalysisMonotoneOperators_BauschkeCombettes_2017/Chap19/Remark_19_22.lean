/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap19.Proposition_19_21

universe u v

namespace ERealFunction

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/- Remark 19.22 recalls that a saddle point yields the affine-objective minimizer statement,
while the phrase "Lagrange multiplier" is terminology rather than new theorem content. -/
#check mem_argmin_of_isSaddlePointOn_lagrangian_equalityConstraintPerturbation

end ERealFunction
