/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.ExcessiveGap

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_39.lean
Definition 6.39 [Chapter6_1.json:91]: a feasible pair `(xBar, uBar)` satisfies the excessive
gap condition with `μ₁ = 0` when the smoothed primal value `f_{μ₂}(xBar)` is bounded above by the
dual value `φ(uBar)`. -/
#check (_root_.satisfiesExcessiveGapConditionWithMu1Zero :
  ∀ {X : Type u} {U : Type v} {Q₁ : Set X} {Q₂ : Set U},
    (fμ₂ : Q₁ → ℝ) → (φ : Q₂ → ℝ) → (xBar : Q₁) → (uBar : Q₂) → Prop)

#check (_root_.satisfiesExcessiveGapConditionWithMu1Zero_iff :
  ∀ {X : Type u} {U : Type v} {Q₁ : Set X} {Q₂ : Set U}
    (fμ₂ : Q₁ → ℝ) (φ : Q₂ → ℝ) (xBar : Q₁) (uBar : Q₂),
    _root_.satisfiesExcessiveGapConditionWithMu1Zero fμ₂ φ xBar uBar ↔
      fμ₂ xBar ≤ φ uBar)
