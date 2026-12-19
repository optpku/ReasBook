/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.SpecialFunctions.Logarithm

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_62.lean
Definition 7.62 defines the logarithmic transform of a strictly positive function `ψ`
by `x ↦ ln (ψ x)`. Mathlib's total `Real.log` defines the pointwise composition
`Real.log ∘ ψ` on all real-valued functions, with positivity assumed where needed. -/
#check (_root_.logarithmicTransform : ∀ {X : Type u}, (X → ℝ) → X → ℝ)

#check (_root_.logarithmicTransform_def :
  ∀ {X : Type u} (ψ : X → ℝ), _root_.logarithmicTransform ψ = Real.log ∘ ψ)

#check (_root_.logarithmicTransform_apply :
  ∀ {X : Type u} (ψ : X → ℝ) (x : X), _root_.logarithmicTransform ψ x = Real.log (ψ x))
