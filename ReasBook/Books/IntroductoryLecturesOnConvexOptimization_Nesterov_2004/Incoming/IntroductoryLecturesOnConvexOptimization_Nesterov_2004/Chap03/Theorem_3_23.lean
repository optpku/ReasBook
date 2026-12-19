/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_5_6
import ReasLib.Analysis.Convex.Subdifferential.WithTop

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_23.lean
Theorem 3.23 concerns an extended-real objective `f` and a feasible point `x0 ∈ Q`.
The hypothesis `IsMinOn f Q xStar` gives the comparison `f xStar ≤ f x0`.
Every ambient subgradient `g` of `f` at `x0` therefore has nonnegative pairing
with the displacement `x0 - xStar` by the sublevel-set inequality. -/
#check (@_root_.subgradient_inner_sub_nonneg_of_isMinOn :
    ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
      {Q : Set V} {f : V → WithTop ℝ} {x0 xStar g : V},
      x0 ∈ Q → IsMinOn f Q xStar → g ∈ ∂ f(x0) → 0 ≤ inner ℝ g (x0 - xStar))
