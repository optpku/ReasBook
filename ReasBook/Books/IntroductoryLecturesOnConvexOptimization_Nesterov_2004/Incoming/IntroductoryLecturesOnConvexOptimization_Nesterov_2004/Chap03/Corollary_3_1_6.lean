/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_5_6
import ReasLib.Analysis.Convex.Subdifferential.WithTop

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Corollary_3_1_6.lean
Corollary 3.1.6 states that if `x0 ∈ Q`, `IsMinOn f Q xStar`, and `g` belongs to the
ambient subdifferential of `f` at `x0`, then the pairing of `g` with the displacement
`x0 - xStar` from the minimizing point to the feasible point is nonnegative.

The shared theorem uses `mem_subdifferential_iff` through
`subgradient_nonneg_on_sublevelSet_of_mem_subdifferential`. Feasibility and minimization
give `f xStar ≤ f x0`, so the sublevel-set inequality applies at `xStar`. -/
#check (@_root_.subgradient_inner_sub_nonneg_of_isMinOn :
    ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
      {Q : Set V} {f : V → WithTop ℝ} {x0 xStar g : V},
      x0 ∈ Q → IsMinOn f Q xStar → g ∈ ∂ f(x0) → 0 ≤ inner ℝ g (x0 - xStar))
