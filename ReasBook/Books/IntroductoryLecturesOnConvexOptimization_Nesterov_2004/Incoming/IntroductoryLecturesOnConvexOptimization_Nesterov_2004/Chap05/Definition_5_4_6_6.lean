/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.CompositionPotential

universe u v w

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_6_6.lean
Definition 5.4.6.6 (2) gives the scalar potential `ψ(x, z) = Φ (ξ x, z)`. It composes the
outer scalar map `Φ` with `Prod.map ξ id`, which sends `(x, z)` to `(ξ x, z)`.
The auxiliary lifted direction `l = (Dξ(x)[h], v)` is the pair `(fderiv ℝ ξ x h, v)`. -/
#check (_root_.compositionPotential :
  ∀ {E₁ : Type u} {E₂ : Type v} {E₃ : Type w},
    (Φ : E₂ × E₃ → ℝ) → (ξ : E₁ → E₂) → E₁ × E₃ → ℝ)

#check (_root_.compositionPotential_apply :
  ∀ {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (x : E₁) (z : E₃),
      compositionPotential Φ ξ (x, z) = Φ (ξ x, z))
