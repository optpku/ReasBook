/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_2
import ReasLib.Analysis.InnerProductSpace.UnitBall

open scoped Gradient

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_5_8.lean
Proposition 1.5.8. The function `x ↦ √(1 + x²)` belongs to the textbook class
`C^{1,1}_1(ℝ)` of continuously differentiable functions with a globally `1`-Lipschitz gradient. -/
#check (_root_.Real.contDiffOne_lipschitzWith_gradient_sqrt_one_add_sq :
  ContDiff ℝ 1 (fun x : ℝ ↦ √(1 + x ^ 2)) ∧
    LipschitzWith 1 (∇ (fun x : ℝ ↦ √(1 + x ^ 2))))
