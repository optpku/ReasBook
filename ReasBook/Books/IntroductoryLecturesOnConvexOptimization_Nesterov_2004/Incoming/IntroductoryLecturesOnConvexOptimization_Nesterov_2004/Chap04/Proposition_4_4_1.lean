/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_4_5
import ReasLib.Analysis.Normed.Operator.MinimalSingularValue

noncomputable section

open scoped MinimalSingularValue

universe u v w

/-
The shared least singular value API defines `ContinuousLinearMap.minimalSingularValue`,
written `σ_min(A)` using the notation from Definition 4.4.5. Its equation
`minimalSingularValue_def` expresses it as the infimum of `‖A x‖ / ‖x‖` over nonzero vectors.
The theorem `minimalSingularValue_nonneg` gives nonnegativity, and
`ContinuousLinearMap.ratio_le_opNorm` gives the upper bound on those quotients by the operator norm.

For `x ≠ 0`, the defining infimum is at most `‖A x‖ / ‖x‖`. Multiplying by `‖x‖` gives the
pointwise lower bound on `‖A x‖`. For `x = 0`, both sides are zero.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Proposition_4_4_1.lean
Proposition 4.4.1. The least singular value of a continuous linear map gives the lower bound
`σ_min(A) * ‖x‖ ≤ ‖A x‖` for every vector `x`, equivalently `‖A x‖ ≥ σ_min(A) * ‖x‖`. -/
#check (@_root_.ContinuousLinearMap.minimalSingularValue_mul_norm_le :
  ∀ {𝕜 : Type w} {E₁ : Type u} {E₂ : Type v} [NormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] (A : E₁ →L[𝕜] E₂) (x : E₁),
    σ_min(A) * ‖x‖ ≤ ‖A x‖)
