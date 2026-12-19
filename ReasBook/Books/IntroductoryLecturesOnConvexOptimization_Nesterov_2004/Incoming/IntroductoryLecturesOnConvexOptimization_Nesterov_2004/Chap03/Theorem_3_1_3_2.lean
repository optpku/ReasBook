/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_3_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_12
import ReasLib.Analysis.Convex.WithTopDirectionalDerivative

universe u

open Set
open scoped WithTopConvexAnalysis

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_3_2.lean
If the real representative of an `ℝ ∪ {+∞}`-valued function is convex on its effective
domain, then its canonical `EReal` embedding has a finite right directional derivative
in every direction at every interior point of that domain. This holds on a topological
real module with continuous addition and scalar multiplication.

`WithTopConvexAnalysis.exists_tendsto_rightDirectionalSlope` gives a finite real limit
of the right secant slopes and eventual finiteness of the forward ray. Interpreting
the limit as the right derivative at zero of the real scalar slice
`α ↦ withTopRealPart f (x + α • p)` gives `HasDirectionalDerivAt` for
`withTopToEReal ∘ f`, and hence `DirectionallyDifferentiableAt`.
-/
#check (@_root_.ConvexOn.directionallyDifferentiableAt_of_memInterior :
  ∀ {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : E → WithTop ℝ}, ConvexOn ℝ (dom f) (withTopRealPart f) →
    ∀ {x p : E}, x ∈ interior (dom f) →
      DirectionallyDifferentiableAt (withTopToEReal ∘ f) x p)

#check (@_root_.ConvexOn.exists_hasDirectionalDerivAt_of_memInterior :
  ∀ {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : E → WithTop ℝ}, ConvexOn ℝ (dom f) (withTopRealPart f) →
    ∀ {x p : E}, x ∈ interior (dom f) →
      ∃ d : ℝ, HasDirectionalDerivAt (withTopToEReal ∘ f) x p d)
