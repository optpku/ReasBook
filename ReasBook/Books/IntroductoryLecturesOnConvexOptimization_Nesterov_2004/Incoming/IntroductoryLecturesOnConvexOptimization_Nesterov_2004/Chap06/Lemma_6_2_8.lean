/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30
import ReasLib.Optimization.Duality.ExcessiveGap

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Lemma_6_2_8.lean
Lemma 6.2.8 establishes the excessive-gap inequality (6.2.31) at x₀(u₀) and V(u₀)
with smoothing parameter L₂(φ). On the convex dual feasible set Q₂, the Lipschitz
within-gradient gives a lower quadratic model for φ. The base-value and gradient
identities and the penalty-corrected upper model for −hatφ bound the penalized
maximand plus the primal offset by that quadratic model. Taking the supremum and
using the feasible maximizer V(u₀) gives f_{L₂(φ)}(x₀(u₀)) ≤ φ(V(u₀)).
-/
#check (_root_.ReasLib.Optimization.Duality.smoothedPrimalObjective_le_dualValue_of_isMaxOn :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₂ : Set E₂}
    {φ hatφ : E₂ → ℝ} {hatf : E₁ → ℝ} {d₂ : E₂ → ℝ}
    {x₀ : E₂ → E₁} {V : E₂ → E₂} {u₀ : E₂} {L₂φ : NNReal}
    (hQ₂_convex : Convex ℝ Q₂)
    (hu₀ : u₀ ∈ Q₂)
    (hφ_hasGradientWithinAt :
      ∀ ⦃u : E₂⦄, u ∈ Q₂ →
        HasGradientWithinAt φ (gradientWithin φ Q₂ u) Q₂ u)
    (hφ_gradient_lipschitz :
      LipschitzOnWith L₂φ (fun u ↦ gradientWithin φ Q₂ u) Q₂)
    (hV_max :
      IsMaxOn
        (fun u ↦
          φ u₀ +
            inner ℝ (gradientWithin φ Q₂ u₀) (u - u₀) -
              ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ))
        Q₂
        (V u₀))
    (hVu₀ : V u₀ ∈ Q₂)
    (hφ_eq :
      φ u₀ = -hatφ u₀ + A (x₀ u₀) u₀ + hatf (x₀ u₀))
    (hgradφ_eq :
      gradientWithin φ Q₂ u₀ =
        (InnerProductSpace.toDual ℝ E₂).symm (A (x₀ u₀)) - gradientWithin hatφ Q₂ u₀)
    (hhatφ_model :
      ∀ ⦃u : E₂⦄, u ∈ Q₂ →
        -hatφ u ≤
          -hatφ u₀ - inner ℝ (gradientWithin hatφ Q₂ u₀) (u - u₀) +
            (L₂φ : ℝ) * d₂ u -
            ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ)),
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ (L₂φ : ℝ) (x₀ u₀) ≤
      φ (V u₀))
