/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_9

import ReasLib.Analysis.Convex.CompositionPotential.SelfConcordance

open ProperCone
open scoped Gradient HessianLocalNorm

noncomputable section

universe u v w

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]

/-- Theorem 5.4.6.10. The pure cubic, cross and compatibility terms in
the third derivative estimate, with the Euclidean product norm. -/
theorem compositionPotential_thirdDirectionalDerivative_le_selfConcordant_sigma_bound
    {dom : Set (E₂ × E₃)} {Q₁ : Set E₁} {K : ConvexCone ℝ E₂}
    {F : E₁ → ℝ} {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {β : NNReal} {x d : E₁} {z : E₃}
    (_hξ : ContDiffAt ℝ 3 ξ x)
    (hΦ_self : @IsStandardSelfConcordantOn (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) dom Φ)
    (hyz : (ξ x, z) ∈ dom)
    (hneg_liftedDirectionDerivative_le_sigmaTwo :
      @hessianLocalNorm (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
        (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z)
        (-compositionSecondLiftedDirectionDerivative ξ x d) ≤
        compositionPotentialSigmaTwo Φ ξ x z d)
    (hξ_compat : IsBetaCompatibleWith Q₁ K F β ξ)
    (hx : x ∈ interior Q₁)
    (hneg_yGradient_mem_innerDual :
      -∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x) ∈ innerDual (K : Set E₂)) :
    thirdDirectionalDerivative (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x d ≤
      2 * (Real.sqrt (compositionPotentialSigmaOne Φ ξ x z d)) ^ (3 : ℕ) +
        3 * Real.sqrt (compositionPotentialSigmaOne Φ ξ x z d) *
          compositionPotentialSigmaTwo Φ ξ x z d +
        3 * (β : ℝ) * compositionPotentialSigmaTwo Φ ξ x z d *
          Real.sqrt (sigmaThree F x d) := by
  have hΦ := (@IsSelfConcordantOnWith.iff_canonical (E₂ × E₃)
    (L2Prod.normedAddCommGroupToProd E₂ E₃) (L2Prod.innerProductSpaceToProd E₂ E₃)
    (L2Prod.completeSpaceToProd E₂ E₃) dom Φ 1).mp hΦ_self
  exact ConvexAnalysis.compositionPotential_d3_le_sigmaBound hΦ hyz
    hneg_liftedDirectionDerivative_le_sigmaTwo (IsBetaCompatibleWith.iff_canonical.mp hξ_compat)
    hx hneg_yGradient_mem_innerDual
