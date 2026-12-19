/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Seminorm.DualBall
import ReasLib.Analysis.Convex.Subdifferential.WithTopRiesz
import ReasLib.Analysis.Convex.Asphericity

universe u

open Metric
open scoped WithTopConvexAnalysis

section

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_7.lean
Definition 7.7 sandwiches the continuous affine supports of a real-valued function at the
origin between two closed dual balls for a chosen seminorm. The inner radius is positive,
and the radii are ordered. For the ambient norm in a complete real inner-product space,
the Riesz identification gives the corresponding sandwich for the vector subdifferential. -/
#check (_root_.SatisfiesAsphericityCondition :
    (E → ℝ) → Seminorm ℝ E → ℝ → ℝ → Prop)

#check (_root_.dualClosedBall :
    Seminorm ℝ E → ℝ → Set (StrongDual ℝ E))

#check (_root_.mem_dualClosedBall_iff :
    ∀ (p : Seminorm ℝ E) (γ : ℝ) (g : StrongDual ℝ E),
      g ∈ dualClosedBall p γ ↔ ∀ x : E, |g x| ≤ γ * p x)

#check (_root_.dualClosedBall_normSeminorm_eq_closedBall :
    ∀ (γ : ℝ), 0 ≤ γ →
      dualClosedBall (normSeminorm ℝ E) γ = closedBall (0 : StrongDual ℝ E) γ)

#check (_root_.satisfiesAsphericityCondition_normSeminorm_iff :
    ∀ (f : E → ℝ) (γ₀ γ₁ : ℝ), SatisfiesAsphericityCondition f (normSeminorm ℝ E) γ₀ γ₁ ↔
      0 < γ₀ ∧
        γ₀ ≤ γ₁ ∧
        closedBall (0 : StrongDual ℝ E) γ₀ ⊆
          {g : StrongDual ℝ E | ∀ y : E, f 0 + g y ≤ f y} ∧
        {g : StrongDual ℝ E | ∀ y : E, f 0 + g y ≤ f y} ⊆
          closedBall (0 : StrongDual ℝ E) γ₁)

end

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

#check (_root_.dualAffineSupport_iff_isSubgradientAt :
    ∀ {f : E → ℝ} {x : E} {g : StrongDual ℝ E},
      (∀ y : E, f x + (g y - g x) ≤ f y) ↔
      IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x ((InnerProductSpace.toDual ℝ E).symm g))

#check (_root_.toDual_symm_mem_subdifferential_iff :
    ∀ {f : E → ℝ} {x : E} {g : StrongDual ℝ E},
      (InnerProductSpace.toDual ℝ E).symm g ∈ ∂ (fun y ↦ (f y : WithTop ℝ))(x) ↔
      ∀ y : E, f x + (g y - g x) ≤ f y)

#check (_root_.toDual_symm_mem_subdifferential_zero_iff :
    ∀ {f : E → ℝ} {g : StrongDual ℝ E},
      (InnerProductSpace.toDual ℝ E).symm g ∈ ∂ (fun y ↦ (f y : WithTop ℝ))((0 : E)) ↔
      ∀ y : E, f 0 + g y ≤ f y)

#check (_root_.satisfiesAsphericityCondition_normSeminorm_iff_subdifferential :
    ∀ (f : E → ℝ) (γ₀ γ₁ : ℝ), SatisfiesAsphericityCondition f (normSeminorm ℝ E) γ₀ γ₁ ↔
      0 < γ₀ ∧
        γ₀ ≤ γ₁ ∧
        closedBall (0 : E) γ₀ ⊆ ∂ (fun y ↦ (f y : WithTop ℝ))((0 : E)) ∧
        ∂ (fun y ↦ (f y : WithTop ℝ))((0 : E)) ⊆ closedBall (0 : E) γ₁)
