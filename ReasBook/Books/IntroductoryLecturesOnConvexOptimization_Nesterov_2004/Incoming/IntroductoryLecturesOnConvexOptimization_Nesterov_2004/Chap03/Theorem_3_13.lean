/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Lipschitz.WithTop

open scoped WithTopConvexAnalysis

/- Theorem 3.13 uses the centered `ℓ₁` estimate from Theorem 3.1.3.1 to bound the image
of the finite real part on the same ball. -/
#check (_root_.ConvexOn.exists_l1_ball_abs_sub_le :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ},
    ConvexOn ℝ (dom f) (withTopRealPart f) →
    ∀ {x₀ : EuclideanSpace ℝ (Fin n)}, x₀ ∈ interior (dom f) →
    ∃ ε > 0, ∃ L > 0,
      (EuclideanSpace.l1Seminorm n).ball x₀ ε ⊆ dom f ∧
        ∀ ⦃y : EuclideanSpace ℝ (Fin n)⦄, y ∈ (EuclideanSpace.l1Seminorm n).ball x₀ ε →
          |withTopRealPart f y - withTopRealPart f x₀| ≤
            L * EuclideanSpace.l1Seminorm n (y - x₀))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_13.lean
The centered estimate gives positive `ε` and `L`. On the resulting open coordinate
`ℓ₁` ball, each finite real value has absolute value at most
`|withTopRealPart f x₀| + L * ε`, so the image is bounded in `ℝ`. -/
#check (_root_.ConvexOn.exists_l1_ball_isBounded_image :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ},
    ConvexOn ℝ (dom f) (withTopRealPart f) →
    ∀ {x₀ : EuclideanSpace ℝ (Fin n)}, x₀ ∈ interior (dom f) →
    ∃ ε > 0,
      (EuclideanSpace.l1Seminorm n).ball x₀ ε ⊆ dom f ∧
        Bornology.IsBounded (withTopRealPart f '' (EuclideanSpace.l1Seminorm n).ball x₀ ε))
