/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_5
import ReasLib.Analysis.Convex.CompositionPotential

open scoped Gradient

universe u v w

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_6_7.lean
Theorem 5.4.6.7 gives the decomposition (5.4.25) for the third directional derivative
`Δ₃ = D³ψ(x, z)[d, d, d]` of `ψ(x, z) = Φ (ξ x, z)` with `z` fixed.
It is the sum of the ambient third derivative along `l = (Dξ(x)[d], 0)` in the
coordinatewise `L²` geometry, three times the mixed Hessian pairing of `l` with
`l' = Dl(x)[d] = (D²ξ(x)[d, d], 0)`, and the pairing of `∇ᵧ Φ(ξ x, z)`
with `D³ξ(x)[d, d, d]`. -/
#check (@_root_.compositionPotential_thirdDirectionalDerivative_eq :
  ∀ {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]
    {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {x d : E₁} {z : E₃},
    ContDiffAt ℝ 3 ξ x →
    @ContDiffAt ℝ _ (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.normedSpaceToProd E₂ E₃ ℝ) ℝ _ _ 3 Φ (ξ x, z) →
    let l : E₂ × E₃ := (fderiv ℝ ξ x d, 0)
    thirdDirectionalDerivative (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x d =
      @thirdDirectionalDerivative (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
        (L2Prod.normedSpaceToProd E₂ E₃ ℝ) Φ (ξ x, z) l +
        (3 : ℝ) * @inner ℝ (E₂ × E₃) (L2Prod.innerProductSpaceToProd E₂ E₃).toInner
          (@hessian (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
            (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃)
            Φ (ξ x, z) l) (compositionSecondLiftedDirectionDerivative ξ x d) +
        inner ℝ (∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x)) (vectorThirdDirectionalDerivative ξ x d))
