/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Normed.Operator.MinimalSingularValue

noncomputable section

universe u v w

/-
The least singular value and `ContinuousLinearMap.opNorm` use the same norm quotients.
The least singular value is their infimum, while `ContinuousLinearMap.ratio_le_opNorm`
bounds them from above. Over an `RCLike` field the infimum can also be taken on the unit
sphere. In finite dimension, `FiniteDimensional.proper` supplies compactness of the
sphere. With finite-dimensional inner-product structure, comparison with the last
entry of `LinearMap.singularValues`, whose entries are nonnegative by
`LinearMap.singularValues_nonneg`, is a further spectral question.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_4_5.lean
Definition 4.4.5. The least singular value of a continuous linear map is the infimum
of its norm quotients over nonzero vectors. -/
#check (@_root_.ContinuousLinearMap.minimalSingularValue :
  ∀ {𝕜 : Type w} {E₁ : Type u} {E₂ : Type v} [NormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂],
    (E₁ →L[𝕜] E₂) → ℝ)

#check (@_root_.minimalSingularValue_def :
  ∀ {𝕜 : Type w} {E₁ : Type u} {E₂ : Type v} [NormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] (A : E₁ →L[𝕜] E₂),
    A.minimalSingularValue =
      sInf (Set.range fun x : {x : E₁ // x ≠ 0} ↦ ‖A x.1‖ / ‖x.1‖))

variable {𝕜 : Type w} {E₁ : Type u} {E₂ : Type v}

namespace MinimalSingularValue

/- Source-facing Lean notation for the textbook least singular value `σ_min(A)`. -/
scoped notation:max "σ_min(" A ")" => ContinuousLinearMap.minimalSingularValue A

end MinimalSingularValue

open scoped MinimalSingularValue

namespace ContinuousLinearEquiv

/- Source-facing Lean notation for the textbook least singular value of a continuous linear
equivalence. -/
scoped notation:max "σ_min(" A ")" => ContinuousLinearEquiv.minimalSingularValue A

section NormBridge

variable [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

/- Thin operator-norm bridge: a continuous linear equivalence carries the operator norm of its
underlying continuous linear map. -/
instance : Norm (E₁ ≃L[𝕜] E₂) where
  norm A := ‖(A : E₁ →L[𝕜] E₂)‖

/-- The operator norm of a continuous linear equivalence's underlying map equals
the norm of the equivalence. -/
@[simp] theorem norm_toContinuousLinearMap (A : E₁ ≃L[𝕜] E₂) :
    ‖A.toContinuousLinearMap‖ = ‖A‖ :=
  rfl

end NormBridge

end ContinuousLinearEquiv
