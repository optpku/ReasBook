/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.SmoothingParameters

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_34.lean
Definition 6.34 [Chapter6_2.json:73]: the smoothness parameters are the ordered pair
`(μ₁, μ₂)` with
`μ₁ = λ₁ ‖A‖_{1,2} √(D₂ / D₁)` and `μ₂ = λ₂ ‖A‖_{1,2} √(D₁ / D₂)`.
The formulas use the scalar norm `‖A‖_{1,2}` of the operator together with the
budgets `D₁`, `D₂` and the weights `λ₁`, `λ₂`, which are positive in the source setting. -/
#check (_root_.ReasLib.Optimization.Duality.smoothingParameters :
  (D1 D2 opNorm12 lambda1 lambda2 : ℝ) → ℝ × ℝ)

#check (_root_.ReasLib.Optimization.Duality.smoothingParameters_fst :
  ∀ (D1 D2 opNorm12 lambda1 lambda2 : ℝ),
    (_root_.ReasLib.Optimization.Duality.smoothingParameters D1 D2 opNorm12 lambda1 lambda2).1 =
      lambda1 * opNorm12 * Real.sqrt (D2 / D1))

#check (_root_.ReasLib.Optimization.Duality.smoothingParameters_snd :
  ∀ (D1 D2 opNorm12 lambda1 lambda2 : ℝ),
    (_root_.ReasLib.Optimization.Duality.smoothingParameters D1 D2 opNorm12 lambda1 lambda2).2 =
      lambda2 * opNorm12 * Real.sqrt (D1 / D2))
