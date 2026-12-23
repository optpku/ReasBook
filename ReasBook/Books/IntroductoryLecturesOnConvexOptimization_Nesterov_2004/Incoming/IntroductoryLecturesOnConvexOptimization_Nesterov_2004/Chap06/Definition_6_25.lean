/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_25.lean
Definition 6.25. The smoothed dual oracle at the fixed iterate `yk` maximizes the
regularized dual maximand `u ↦ A yk u - hatφ u - (μ : ℝ) * d₂ u` over `Q₂`,
where `hatφ` is the dual penalty, `d₂` is the prox-function, and `μ : NNReal`
is the smoothing parameter. The argmax consists of the points in `Q₂` whose
maximand value is at least that of every point in `Q₂`.
-/
#check (_root_.smoothedPrimalObjectiveArgmax :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ),
    E₁ → Set E₂)

#check (_root_.smoothedPrimalObjectiveMaximand :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ) (x : E₁), E₂ → ℝ)

#check (_root_.mem_smoothedPrimalObjectiveArgmax_iff :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ)
    (x : E₁) (u : E₂),
    u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x ↔
      u ∈ Q₂ ∧ IsMaxOn (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ x) Q₂ u)

section

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

variable (A : E₁ →L[ℝ] StrongDual ℝ E₂) (yk : E₁) (μ : NNReal)
  (Q₂ : Set E₂) (hatφ d₂ : E₂ → ℝ) (u : E₂)

#check (_root_.mem_smoothedPrimalObjectiveArgmax_iff A Q₂ hatφ d₂ (μ : ℝ) yk u :
  u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ (μ : ℝ) yk ↔
    u ∈ Q₂ ∧ IsMaxOn (fun v ↦ A yk v - hatφ v - (μ : ℝ) * d₂ v) Q₂ u)

end
