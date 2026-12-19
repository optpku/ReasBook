/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_6
import ReasLib.Analysis.Convex.CompositionPotential

universe u v w

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_6_5.lean
Theorem 5.4.6.5 gives the decomposition (5.4.24), `Δ₂ = σ₁ + σ₂`, for
`ψ(x, z) = Φ (ξ x, z)`. Here `Δ₂` differentiates the fixed-`z` slice along `d` twice.
The first summand is the ambient Hessian quadratic form on `(Dξ(x)[d], 0)` in the
coordinatewise `L²` geometry. The second pairs the first-coordinate slice gradient with
`D²ξ(x)[d, d]`. The second coordinate stays fixed throughout. -/
#check (@_root_.compositionPotential_secondDirectionalDerivative_eq_sigmaSum :
  ∀ {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]
    {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {x d : E₁} {z : E₃},
    ContDiffAt ℝ 2 ξ x →
    ContDiffAt ℝ 2 (Φ ∘ WithLp.ofLp) (WithLp.toLp 2 (ξ x, z)) →
    secondDirectionalDerivative (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x d =
      compositionPotentialSigmaOne Φ ξ x z d + compositionPotentialSigmaTwo Φ ξ x z d)

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]

/-- The second-order fixed-coordinate composition rule with the outer smoothness hypothesis
stated on the raw product equipped with its transported `L²` norm. -/
theorem compositionPotential_secondDerivative_eq_sigmaSum_rawL2
    {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {x d : E₁} {z : E₃}
    (hξ : ContDiffAt ℝ 2 ξ x)
    (hΦ : @ContDiffAt ℝ _ (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.normedSpaceToProd E₂ E₃ ℝ) ℝ _ _ 2 Φ (ξ x, z)) :
    secondDirectionalDerivative (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x d =
      compositionPotentialSigmaOne Φ ξ x z d + compositionPotentialSigmaTwo Φ ξ x z d := by
  have hΦlp : ContDiffAt ℝ 2 (Φ ∘ WithLp.ofLp) (WithLp.toLp 2 (ξ x, z)) :=
    (@ContinuousLinearEquiv.contDiffAt_comp_iff ℝ (E₂ × E₃) ℝ (WithLp 2 (E₂ × E₃))
      _ (L2Prod.normedAddCommGroupToProd E₂ E₃) (L2Prod.normedSpaceToProd E₂ E₃ ℝ)
      _ _ _ _ Φ (ξ x, z) 2
      (@LinearIsometryEquiv.toContinuousLinearEquiv ℝ ℝ (WithLp 2 (E₂ × E₃)) (E₂ × E₃)
        _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
        _ (L2Prod.seminormedAddCommGroupToProd E₂ E₃) _ Prod.instModule
        (@LinearIsometryEquiv.symm ℝ ℝ (E₂ × E₃) (WithLp 2 (E₂ × E₃))
          _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
          (L2Prod.seminormedAddCommGroupToProd E₂ E₃) _ Prod.instModule _
          (L2Prod.toLpLinearIsometryEquiv E₂ E₃)))).mpr hΦ
  exact compositionPotential_secondDirectionalDerivative_eq_sigmaSum hξ hΦlp
