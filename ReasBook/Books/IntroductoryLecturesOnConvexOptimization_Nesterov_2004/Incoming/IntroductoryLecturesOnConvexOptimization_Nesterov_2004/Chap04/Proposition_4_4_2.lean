/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_4_1
import ReasLib.Analysis.Normed.Operator.MinimalSingularValue

open scoped MinimalSingularValue

universe u v w

/-
Definition 4.4.5 writes the least singular value as `σ_min(A)`, the infimum of
`‖A x‖ / ‖x‖` over nonzero vectors. For a continuous linear equivalence, the
inverse estimate `‖x‖ ≤ ‖A.symm‖ * ‖A x‖` gives the lower bound on each ratio.
For the reverse bound, Proposition 4.4.1 applied to `A.symm y` gives
`‖A.symm y‖ ≤ (1 / σ_min(A)) * ‖y‖` when the domain is nontrivial.
Taking the operator norm of the inverse yields `‖A.symm‖ ≤ 1 / σ_min(A)`,
and comparing reciprocals gives `σ_min(A) ≤ 1 / ‖A.symm‖`.
In the subsingleton case, both the least singular value and the inverse norm
are zero.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Proposition_4_4_2.lean
Proposition 4.4.2. The least singular value of an invertible continuous linear operator
equals the reciprocal of the operator norm of its inverse. -/
#check (@_root_.ContinuousLinearEquiv.minimalSingularValue_eq_inv_norm_symm :
  ∀ {𝕜 : Type w} {E₁ : Type u} {E₂ : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] (A : E₁ ≃L[𝕜] E₂),
    A.minimalSingularValue = 1 / ‖A.symm‖)
