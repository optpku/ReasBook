/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_53
import ReasLib.Optimization.Algorithms.LinearOracleError

open scoped WeightSequenceNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_66.lean
Definition 6.66 gives the quantity `\hat{B}_{v,t}` for the strong-convex conditional-gradient
error term. The sequence `a` determines both the initial weight `a 0` and the accumulated
weights `A[a](k)`. The initial contribution is `a 0 * V0`, where `V0` is the initial gap.
The companion equality gives the finite-sum expansion of the scaled contribution over
indices `1` through `t`. -/
#check (_root_.stronglyConvexLinearOracleErrorBound :
  ℝ → (ℕ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)

#check (_root_.stronglyConvexLinearOracleErrorBound_def :
  ∀ (V0 : ℝ) (a : ℕ → ℝ) (v Gv D sigmaPsi : ℝ) (t : ℕ),
    stronglyConvexLinearOracleErrorBound V0 a v Gv D sigmaPsi t =
      a 0 * V0 +
        Finset.sum (Finset.Icc 1 t)
            (fun k ↦ Real.rpow (a k) (1 + 2 * v) / Real.rpow (A[a](k)) (2 * v)) *
          (Gv ^ (2 : ℕ) * Real.rpow D (2 * v) / (2 * sigmaPsi)))
