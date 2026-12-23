/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.ConeCompositionBarrier

universe u v w

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_6_5.lean
Definition 5.4.6.5. Given a barrier `F` on `Q₁`, a barrier `Φ` on `Q₂`, a map
`ξ : Q₁ → E₂` and a compatibility parameter `β`, the composed barrier is
`Ψ(x, z) = Φ(ξ(x), z) + β^3 F(x)`. -/
#check (_root_.coneCompositionBarrier :
  ∀ {E₁ : Type u} {E₂ : Type v} {E₃ : Type w},
    (E₁ → ℝ) → (E₂ × E₃ → ℝ) → (E₁ → E₂) → NNReal → E₁ × E₃ → ℝ)

#check (_root_.coneCompositionBarrier_apply :
  ∀ {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal) (x : E₁) (z : E₃),
    _root_.coneCompositionBarrier F Φ ξ β (x, z) = Φ (ξ x, z) + ((β : ℝ) ^ 3) * F x)
