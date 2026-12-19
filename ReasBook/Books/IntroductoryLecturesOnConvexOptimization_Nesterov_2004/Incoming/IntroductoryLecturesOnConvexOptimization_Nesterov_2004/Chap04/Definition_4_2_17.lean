/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_11

import ReasLib.Optimization.ConditionNumber.HigherOrder

universe u

scoped[FunctionClasses] notation:50 f:50 " ∈ " "𝓕₂₃" => IsInFunctionClassF23 f

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_2_17.lean
Definition 4.2.17. A function in `𝓕₂₃` has positive finite uniform-convexity parameters
`σ[2](f)` and `σ[3](f)` and a finite Lipschitz constant `L[3](f)` for its second Taylor
coefficient. The two uniform-convexity certificates supply the finite parameters, and
the degree-three Taylor-Lipschitz certificate supplies the finite Lipschitz bound.
The positivity of both parameters follows from the uniform-convexity certificates. -/
#check (@_root_.IsInFunctionClassF23 :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], (E → ℝ) → Prop)

#check (@_root_.IsInFunctionClassF23.sigma_pos :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : IsInFunctionClassF23 f),
    0 < @uniformConvexityParameterOfDegree E _ _ f 2 hf.degreeTwo_uniform ∧
    0 < @uniformConvexityParameterOfDegree E _ _ f 3 hf.degreeThree_uniform)
