/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_11

import ReasLib.Optimization.ConditionNumber.HigherOrder

universe u

scoped[FunctionClasses] notation:50 f:50 " ∈ " "𝓕₂Lip" => IsInFunctionClassF2Lip f

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_2_18.lean
Definition 4.2.18. A function in `𝓕₂Lip` has a finite positive degree-two uniform-convexity
parameter `σ[2](f)` and finite derivative Lipschitz constants `L[2](f)` and `L[3](f)`.
Positivity of the parameter follows from the degree-two uniform-convexity certificate. -/
#check (@_root_.IsInFunctionClassF2Lip :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], (E → ℝ) → Prop)

#check (@_root_.IsInFunctionClassF2Lip.sigma_pos :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : IsInFunctionClassF2Lip f),
    0 < @uniformConvexityParameterOfDegree E _ _ f 2 hf.degreeTwo_uniform)
