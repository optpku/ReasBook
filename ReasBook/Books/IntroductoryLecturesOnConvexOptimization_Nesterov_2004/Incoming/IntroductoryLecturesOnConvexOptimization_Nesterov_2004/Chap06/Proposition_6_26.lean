/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.PrimalDualGap

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_26.lean
Proposition 6.26 [Chapter6_2.json:74]. The scalar `opNorm12` is the induced norm `‖A‖_{1,2}`.
Substituting the smoothing parameter formulas into the upper bound on the duality gap
reduces both terms to multiples of `opNorm12 * √(D₁ * D₂)`. -/
#check (_root_.ReasLib.Optimization.Duality.gap_le_symmetric_smoothing_bound :
    ∀ {X : Type u} {U : Type v} {f : X → ℝ} {φ : U → ℝ} {xBar : X} {uBar : U}
      {D₁ D₂ lambda₁ lambda₂ μ₁ μ₂ opNorm12 : ℝ},
      0 < D₁ → 0 < D₂ →
      μ₁ = lambda₁ * opNorm12 * Real.sqrt (D₂ / D₁) →
      μ₂ = lambda₂ * opNorm12 * Real.sqrt (D₁ / D₂) →
      f xBar - φ uBar ≤ μ₁ * D₁ + μ₂ * D₂ →
      f xBar - φ uBar ≤ (lambda₁ + lambda₂) * opNorm12 * Real.sqrt (D₁ * D₂))
