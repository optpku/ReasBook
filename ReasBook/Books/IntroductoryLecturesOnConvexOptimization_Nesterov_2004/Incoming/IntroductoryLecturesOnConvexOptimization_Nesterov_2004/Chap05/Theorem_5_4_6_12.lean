/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_7
import ReasLib.Analysis.Convex.ConeCompositionBarrier.ThirdDerivative

noncomputable section

open scoped Gradient

universe u v w

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_6_12.lean
Theorem 5.4.6.12 bounds D₃ of the fixed-z slice by twice the cube of √D₂.
The potential's ambient cubic, mixed Hessian and dual-cone contributions give the
σ₁, σ₂, σ₃ estimate. The second-derivative lower bound gives
s = σ₁ + σ₂ + β² σ₃, and for t = √σ₁ + β √σ₃ the scalar bound is
t (3 s - t²) ≤ 2 (√s)³. -/
#check (@_root_.ConvexAnalysis.coneBarrier_slice_d3_le :
  ∀ {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃],
  ∀ (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal)
    (x : E₁) (z : E₃) (h : E₁)
    {Q₁ : Set E₁} {Q₂ : Set (E₂ × E₃)} {K : ConvexCone ℝ E₂}
    (_ : @ConvexAnalysis.IsStandardSelfConcordantOn (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) (interior Q₂) Φ)
    (_ : (ξ x, z) ∈ interior Q₂)
    (_ : @ConvexAnalysis.hessianLocalNorm (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z)
      (-(ReasLib.secondDirectionalFDeriv ξ x h, 0)) ≤ compositionPotentialSigmaTwo Φ ξ x z h)
    (_ : ConvexAnalysis.IsBetaCompatibleWith Q₁ K F β ξ) (_ : x ∈ interior Q₁)
    (_ : -∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x) ∈ ProperCone.innerDual (K : Set E₂)),
    thirdDirectionalDerivative (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h ≤
      2 * (Real.sqrt (secondDirectionalDerivative
        (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h)) ^ 3)

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]

/-- Theorem 5.4.6.12: assume `Φ` is standard self-concordant at `(ξ x, z)`, `ξ` is
`β`-compatible with the barrier `F` on `Q₁`, and the local hypotheses used in
Theorem 5.4.6.10 hold for the slice `x' ↦ compositionPotential Φ ξ (x', z)`. The hidden
`β ≥ 1`, `C³`, and barrier inputs needed for the slice second-derivative estimate come from the
compatibility owner `hξ_compat`. Then the slice
`Ψ(x') = coneCompositionBarrier F Φ ξ β (x', z)` satisfies the third-derivative inequality
`D₃ ≤ 2 D₂^(3/2)` at `x` in direction `h`. -/
theorem coneCompositionBarrier_slice_selfConcordant_bound
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal)
    (x : E₁) (z : E₃) (h : E₁)
    {Q₁ : Set E₁} {Q₂ : Set (E₂ × E₃)} {K : ConvexCone ℝ E₂}
    (hΦ : @_root_.IsStandardSelfConcordantOn (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) (interior Q₂) Φ)
    (hyz : (ξ x, z) ∈ interior Q₂)
    (hneg_liftedDirectionDerivative_le_sigmaTwo : @ConvexAnalysis.hessianLocalNorm (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z)
      (-compositionSecondLiftedDirectionDerivative ξ x h) ≤ compositionPotentialSigmaTwo Φ ξ x z h)
    (hξ_compat : _root_.IsBetaCompatibleWith Q₁ K F β ξ) (hx : x ∈ interior Q₁)
    (hneg_yGradient_mem_innerDual : -∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x) ∈ ProperCone.innerDual (K : Set E₂)) :
    thirdDirectionalDerivative (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h ≤
      2 * (Real.sqrt (secondDirectionalDerivative
        (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h)) ^ 3 := by
  have hΦ' := (@IsSelfConcordantOnWith.iff_canonical (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃)
    (interior Q₂) Φ 1).mp hΦ
  exact ConvexAnalysis.coneBarrier_slice_d3_le F Φ ξ β x z h hΦ' hyz
    hneg_liftedDirectionDerivative_le_sigmaTwo (IsBetaCompatibleWith.iff_canonical.mp hξ_compat)
    hx hneg_yGradient_mem_innerDual
