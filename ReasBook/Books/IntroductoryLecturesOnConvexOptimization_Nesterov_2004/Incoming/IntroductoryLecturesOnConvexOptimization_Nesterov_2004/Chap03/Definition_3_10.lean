/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_2_3

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_10.lean
For two functions `f₁ f₂ : Q → ℝ` on an arbitrary domain `Q`, a weight
`lam ∈ [0, 1]` is a minimax linearization parameter when the extended-real
infimum of their pointwise maximum equals that of the affine combination
`x ↦ lam * f₁ x + (1 - lam) * f₂ x`.
-/
#check (_root_.IsMinimaxLinearizationParameter :
  {Q : Type u} → (Q → ℝ) → (Q → ℝ) → unitInterval → Prop)

#check (_root_.isMinimaxLinearizationParameter_iff :
  ∀ {Q : Type u} (f₁ f₂ : Q → ℝ) (lam : unitInterval),
    IsMinimaxLinearizationParameter f₁ f₂ lam ↔
      sInf (Set.range fun x ↦ ((max (f₁ x) (f₂ x) : ℝ) : EReal)) =
        sInf (Set.range fun x ↦ ((AffineMap.lineMap (f₂ x) (f₁ x) (lam : ℝ) : ℝ) : EReal)))
