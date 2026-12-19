/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Subdifferential.WithTop
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_5_6

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Corollary_3_1_5_1.lean
For an `ℝ ∪ {+∞}`-valued objective `f` on a real inner-product space, feasibility of `x0`
and minimization on `Q` give `f xStar ≤ f x0`. Together with `g ∈ ∂ f(x0)`, this comparison
gives a nonnegative pairing of `g` with the displacement `x0 - xStar` from the minimizer to
the feasible point. Membership in the subdifferential is equivalent to `IsSubgradientAt`
by `mem_subdifferential_iff`. The corollary uses the shared minimizer theorem directly,
which applies the sublevel-set inequality to this objective comparison. -/
#check (@_root_.subgradient_inner_sub_nonneg_of_isMinOn :
    ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
      {Q : Set V} {f : V → WithTop ℝ} {x0 xStar g : V},
      x0 ∈ Q → IsMinOn f Q xStar → g ∈ ∂ f(x0) → 0 ≤ inner ℝ g (x0 - xStar))
