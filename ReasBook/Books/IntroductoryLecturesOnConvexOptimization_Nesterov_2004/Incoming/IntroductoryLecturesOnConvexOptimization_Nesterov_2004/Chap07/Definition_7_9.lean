/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.MethodRadiusBound

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_9.lean
Definition 7.9: the a priori radius estimate attached to a function `f`, a base point `x0`,
and a scalar `γ₀` is the quantity `γ₀⁻¹ f(x₀)`.
-/
#check (_root_.aPrioriRadiusEstimate : ∀ {X : Type u}, (X → ℝ) → ℝ → X → ℝ)

#check (_root_.aPrioriRadiusEstimate_eq_div :
  ∀ {X : Type u} (f : X → ℝ) (γ₀ : ℝ) (x0 : X),
    _root_.aPrioriRadiusEstimate f γ₀ x0 = f x0 / γ₀)
