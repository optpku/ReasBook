/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.PrimalDualGap

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_27.lean
Proposition 6.27 [Chapter6_1.json:79].
Positivity of `lambda₁`, `lambda₂`, `μ₁`, and `μ₂` is redundant for the inequality,
since the parameter equations rewrite its upper bound by equality.
-/
#check (@_root_.ReasLib.Optimization.Duality.gap_le_symmetric_smoothing_bound.{u, v} :
  ∀ {X : Type u} {U : Type v}
    {f : X → ℝ} {φ : U → ℝ} {xBar : X} {uBar : U}
    {D₁ D₂ lambda₁ lambda₂ μ₁ μ₂ opNorm12 : ℝ},
    0 < D₁ → 0 < D₂ →
    μ₁ = lambda₁ * opNorm12 * Real.sqrt (D₂ / D₁) →
    μ₂ = lambda₂ * opNorm12 * Real.sqrt (D₁ / D₂) →
    f xBar - φ uBar ≤ μ₁ * D₁ + μ₂ * D₂ →
    f xBar - φ uBar ≤ (lambda₁ + lambda₂) * opNorm12 * Real.sqrt (D₁ * D₂))
