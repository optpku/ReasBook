/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Topology.MetricSpace.Lipschitz
import ReasLib.Analysis.OneVariable.RiemannSum
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_3_12

open scoped Interval

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_3_13.lean
Proposition 1.3.13 bounds the unit-interval quadrature error by summing the Lipschitz triangle
bounds on the uniform cells. The second check records the grid-count criterion for tolerance ε.
-/
#check (_root_.ReasLib.OneVariable.abs_integral_sub_rightEndpointUniformGridRiemannSum_le :
  ∀ (f : ℝ → ℝ) (L : NNReal) (N : ℕ+),
    LipschitzOnWith L f (Set.Icc (0 : ℝ) 1) →
      |(∫ x in (0 : ℝ)..1, f x) - uniformGridRiemannSum f N| ≤ (L : ℝ) / (2 * (N : ℝ)))

#check (_root_.ReasLib.OneVariable.abs_integral_sub_rightEndpointUniformGridRiemannSum_le_eps :
  ∀ (f : ℝ → ℝ) (L : NNReal) (N : ℕ+),
    LipschitzOnWith L f (Set.Icc (0 : ℝ) 1) →
      ∀ {ε : ℝ}, 0 < ε → (L : ℝ) / (2 * ε) ≤ (N : ℝ) →
        |(∫ x in (0 : ℝ)..1, f x) - uniformGridRiemannSum f N| ≤ ε)
