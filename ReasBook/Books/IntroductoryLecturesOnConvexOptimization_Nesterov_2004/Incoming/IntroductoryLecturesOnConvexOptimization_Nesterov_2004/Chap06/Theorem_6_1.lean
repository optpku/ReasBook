/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_30
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30
import ReasLib.Analysis.Convex.RegularizedMaximizer
import ReasLib.Analysis.Convex.RegularizedMax.Gradient

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Theorem_6_1.lean
Nesterov's regularized maximization theorem gives attained values, convexity, continuous
differentiability, the flipped-operator derivative formula, and its global Lipschitz bound.
-/
#check (_root_.smoothedObjective_properties :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) {μ : ℝ}
    (uMu : E₁ → E₂)
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hQ_nonempty : Q.Nonempty)
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ x, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    (huMu : ∀ x, uMu x ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x),
    (∀ x,
        smoothedPrimalObjective A Q 0 phiHat d2 μ x =
          smoothedPrimalObjectiveMaximand A phiHat d2 μ x (uMu x)) ∧
      ConvexOn ℝ Set.univ (smoothedPrimalObjective A Q 0 phiHat d2 μ) ∧
      ContDiff ℝ 1 (smoothedPrimalObjective A Q 0 phiHat d2 μ) ∧
      (∀ x, HasFDerivAt (smoothedPrimalObjective A Q 0 phiHat d2 μ) (A.flip (uMu x)) x) ∧
      LipschitzWith (Real.toNNReal ((1 / μ) * ‖A‖ ^ (2 : ℕ))) (fun x ↦ A.flip (uMu x)))

#check (_root_.smoothedPrimalObjectiveArgmax.value_eq :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {A : E₁ →L[ℝ] StrongDual ℝ E₂} {Q : Set E₂} {phiHat d2 : E₂ → ℝ} {μ : ℝ}
    {x : E₁} {u : E₂}
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x),
    smoothedPrimalObjective A Q 0 phiHat d2 μ x =
      smoothedPrimalObjectiveMaximand A phiHat d2 μ x u)

#check (_root_.smoothedObjective_existsUnique_attained :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) (μ : ℝ)
    (hargmax_unique : ∀ x, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    (x : E₁),
    ∃! u,
      u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x ∧
        smoothedPrimalObjective A Q 0 phiHat d2 μ x =
          smoothedPrimalObjectiveMaximand A phiHat d2 μ x u)

#check (_root_.smoothedPrimalObjectiveMaximand_convexOn :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (phiHat d2 : E₂ → ℝ) (μ : ℝ) (u : E₂),
    ConvexOn ℝ Set.univ (fun x : E₁ ↦ smoothedPrimalObjectiveMaximand A phiHat d2 μ x u))

#check (_root_.smoothedObjective_convex :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) (μ : ℝ)
    (hQ_nonempty : Q.Nonempty) (hQ_closed : IsClosed Q) (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ x, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x),
    ConvexOn ℝ Set.univ (smoothedPrimalObjective A Q 0 phiHat d2 μ))

#check (_root_.smoothedObjective_slice_strongConvexOn :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) {μ : ℝ}
    (hphi : ConvexOn ℝ Q phiHat)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (x : E₁),
    StrongConvexOn Q μ (fun u ↦ phiHat u + μ * d2 u - A x u))

#check (_root_.smoothedPrimalObjectiveArgmax.isMinOnSlice :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) {μ : ℝ}
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {x : E₁} {u : E₂}
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x),
    u ∈ Q ∧ IsMinOn (fun v ↦ phiHat v + μ * d2 v - A x v) Q u)

#check (_root_.smoothedPrimalObjectiveArgmax.selected_norm_sub_le :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) {μ : ℝ}
    (uMu : E₁ → E₂)
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hphi : ConvexOn ℝ Q phiHat)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (huMu : ∀ x, uMu x ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    (x y : E₁),
    ‖uMu x - uMu y‖ ≤ ((1 / μ) * ‖A‖) * ‖x - y‖)

#check (_root_.nesterovSmoothedObjective_hasFDerivAt :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) {μ : ℝ}
    (uMu : E₁ → E₂)
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hQ_nonempty : Q.Nonempty)
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ y, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ y)
    (huMu : ∀ y, uMu y ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ y)
    (x : E₁),
    HasFDerivAt (smoothedPrimalObjective A Q 0 phiHat d2 μ) (A.flip (uMu x)) x)

#check (_root_.smoothedObjective_gradient_lipschitz :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) {μ : ℝ}
    (uMu : E₁ → E₂)
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hQ_nonempty : Q.Nonempty)
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ x, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    (huMu : ∀ x, uMu x ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x),
    LipschitzWith (Real.toNNReal ((1 / μ) * ‖A‖ ^ (2 : ℕ))) (fun x ↦ A.flip (uMu x)))

#check (_root_.smoothedObjective_contDiff :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) {μ : ℝ}
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hQ_nonempty : Q.Nonempty)
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ x, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x),
    ContDiff ℝ 1 (smoothedPrimalObjective A Q 0 phiHat d2 μ))
