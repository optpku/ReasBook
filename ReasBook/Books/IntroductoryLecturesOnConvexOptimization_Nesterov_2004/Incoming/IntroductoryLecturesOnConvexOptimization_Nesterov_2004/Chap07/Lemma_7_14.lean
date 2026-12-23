/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_44
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_58
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_62

import ReasLib.Optimization.Algorithms.Subgradient.LogBarrier

open scoped Gradient

universe u

-- Proof sketch: differentiate `x ↦ log (ψ x)` on `interior Q`, use
-- `∇ log(ψ x) = ψ(x)⁻¹ ∇ ψ(x)`, divide the assumed dual-norm bound
-- `‖∇ ψ(x)‖ₓ* ≤ ψ(x)` by the positive value `ψ(x)`, and record the resulting witness-level bound
-- `‖-∇ (logarithmicTransform ψ) x‖ₓ* ≤ 1` for the same constrained subgradient of
-- `y ↦ -logarithmicTransform ψ y`; the barrier-subgradient-class conclusion is then the derived
-- existential corollary. For concavity, compose the concave map `ψ` on
-- `interior Q` with the concave increasing function `log` on `(0, ∞)`.

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_14.lean
For a positive concave function on the interior of a feasible set, a gradient dual norm bounded
by the function value gives a constrained subgradient of the negative logarithmic transform.
The witness is the negative logarithmic gradient and has dual norm at most one. It gives
membership in the corresponding barrier subgradient class. The logarithmic transform is concave.

The logarithmic concavity and chain rule are recorded in `ConcaveOn.logarithmicTransform` and
`HasGradientAt.logarithmicTransform`. The affine upper support and normalized dual-norm
calculation are recorded in the private theorems `logarithmicTransform_upperSupport` and
`dualNorm_neg_gradient_logarithmicTransform_le_one` in the logarithmic barrier module.
-/
#check (@_root_.logarithmicTransform_barrierSubgradient :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {Q : Set E} {ψ : E → ℝ} {pointNorm : interior Q → Seminorm ℝ E}
    (hpointNorm : ∀ x : interior Q, Seminorm.IsNorm (pointNorm x))
    (hψ_grad : ∀ x : interior Q, HasGradientAt ψ (∇ ψ x) x)
    (hψ_concave : ConcaveOn ℝ (interior Q) ψ)
    (hψ_pos : ∀ x : interior Q, 0 < ψ x)
    (hψ_dual_bound : ∀ x : interior Q,
      @Seminorm.dualNorm E _ _ (pointNorm x) _ (hpointNorm x) (∇ ψ x) ≤ ψ x),
    (∀ x : interior Q,
        -∇ (logarithmicTransform ψ) x ∈
          subdifferentialWithin (interior Q) (-logarithmicTransform ψ) x ∧
          @Seminorm.dualNorm E _ _ (pointNorm x) _ (hpointNorm x)
            (-∇ (logarithmicTransform ψ) x) ≤ 1) ∧
      (fun y ↦ -logarithmicTransform ψ y) ∈
        barrierSubgradientClass (interior Q) (interior Q) pointNorm hpointNorm 1 ∧
      ConcaveOn ℝ (interior Q) (logarithmicTransform ψ))
