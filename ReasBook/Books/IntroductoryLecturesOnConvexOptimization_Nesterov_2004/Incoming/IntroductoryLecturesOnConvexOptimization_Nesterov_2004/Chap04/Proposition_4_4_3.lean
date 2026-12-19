/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_4_1
import ReasLib.Analysis.Normed.Operator.MinimalSingularValue

noncomputable section

open scoped MinimalSingularValue

universe u₀ u₁ u₂ u₃

/-
Definition 4.4.5 writes the shared `ContinuousLinearMap.minimalSingularValue` as `σ_min`.
The equation `minimalSingularValue_def` gives the infimum of norm quotients, and
`minimalSingularValue_eq_zero` handles the subsingleton domain. The corresponding
composition estimate for the operator norm is the upper bound
`ContinuousLinearMap.opNorm_comp_le`.

Apply `ContinuousLinearMap.minimalSingularValue_mul_norm_le` (Proposition 4.4.1) first
to `A₁` at `A₂ x`, obtaining `‖A₁ (A₂ x)‖ ≥ σ_min(A₁) * ‖A₂ x‖`, and then to `A₂`
at `x` to bound `‖A₂ x‖` from below by `σ_min(A₂) * ‖x‖`. Nonnegativity of
`σ_min(A₁)` allows these bounds to be combined. Dividing by `‖x‖` for each nonzero
`x` gives the lower bound for the infimum `σ_min(A₁.comp A₂)`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Proposition_4_4_3.lean
Proposition 4.4.3. The least singular value is supermultiplicative under composition,
so `σ_min(A₁.comp A₂)` is at least `σ_min(A₁) * σ_min(A₂)`. -/
#check (@_root_.ContinuousLinearMap.mul_minimalSingularValue_le_comp :
  ∀ {𝕜 : Type u₃} {E₀ : Type u₀} {E₁ : Type u₁} {E₂ : Type u₂}
    [NormedField 𝕜]
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (A₁ : E₁ →L[𝕜] E₂) (A₂ : E₀ →L[𝕜] E₁),
    σ_min(A₁.comp A₂) ≥ σ_min(A₁) * σ_min(A₂))
