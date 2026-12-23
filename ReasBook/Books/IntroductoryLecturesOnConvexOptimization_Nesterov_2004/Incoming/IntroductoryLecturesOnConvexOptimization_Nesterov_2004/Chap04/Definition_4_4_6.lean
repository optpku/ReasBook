/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_4_5

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped InnerProduct MinimalSingularValue

universe u v w

variable {𝕜 : Type w} {E₁ : Type u} {E₂ : Type v}

/-
For a continuous linear map `A : E₁ →L[𝕜] E₂`, ReasLib defines
`ContinuousLinearMap.minimalSingularValue` as the infimum of the norm quotients
`‖A x‖ / ‖x‖` over nonzero vectors, as recorded by `minimalSingularValue_def`.
Definition 4.4.5 supplies the notation `σ_min(A)`. Over an `RCLike` field,
`minimalSingularValue_eq_sInf_norm_image_unitSphere` identifies this value with
the infimum of `‖A x‖` over the unit sphere in any dimension.

Mathlib supplies the Hilbert adjoint `ContinuousLinearMap.adjoint`, written
`A†`, over `RCLike` scalars between complete inner product spaces. The primal
and dual nondegeneracy conditions are the strict positivity of the least
singular values of `A` and `A†`, respectively.
-/

section Primal

variable [NormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
variable (A : E₁ →L[𝕜] E₂)

set_option linter.hashCommand false in
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_4_6.lean
Definition 4.4.6: primal nondegeneracy is the canonical positivity proposition
`0 < σ_min(A)`. -/
#check ((0 < σ_min(A)) : Prop)

end Primal

section Dual

variable [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
variable (A : E₁ →L[𝕜] E₂)

set_option linter.hashCommand false in
/- Dual nondegeneracy is the canonical positivity proposition `0 < σ_min(A†)`. -/
#check ((0 < σ_min(A†)) : Prop)

end Dual
