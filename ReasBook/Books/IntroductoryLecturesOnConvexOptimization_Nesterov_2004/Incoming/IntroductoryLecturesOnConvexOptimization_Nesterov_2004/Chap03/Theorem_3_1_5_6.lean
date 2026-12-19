/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_18
import ReasLib.Analysis.Convex.Subdifferential.WithTop

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_5_6.lean
Theorem 3.1.5.6 gives a nonnegative pairing between a subgradient at a feasible point
and the displacement from a minimizing point to that feasible point. The textbook
states the result on ℝⁿ, and the argument applies in any real inner-product space.
Subgradient membership puts `x0` in the effective domain, and `f xStar ≤ f x0`
puts `xStar` there as well. -/
#check (@_root_.subgradient_inner_sub_nonneg_of_isMinOn :
    ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
      {Q : Set V} {f : V → WithTop ℝ} {x0 xStar g : V},
      x0 ∈ Q → IsMinOn f Q xStar → g ∈ ∂ f(x0) → 0 ≤ inner ℝ g (x0 - xStar))
