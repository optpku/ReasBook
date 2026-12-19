/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_2
import ReasLib.Analysis.Convex.BetaCompatibility

-- Declarations for this item will be appended below by the statement pipeline.

open scoped HessianLocalNorm

noncomputable section

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

-- Proof sketch: for a fixed interior point `x`, replace `h` by `-h`. The second directional
-- derivative and the Hessian local norm are even in `h`, while the third directional derivative
-- is odd, so the two displayed cone-membership conditions transform into one another.
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_6_1.lean
Theorem 5.4.6.1: for a map `ξ`, the cone-order bound
`D³ξ(x)[h,h,h] \preceq_K -3β D²ξ(x)[h,h] ‖h‖[F; x]` on `interior Q₁` is equivalent to the same
bound with `D³ξ(x)[h,h,h]` replaced by `-D³ξ(x)[h,h,h]`. The check uses the chapter's
vector-valued directional derivatives and barrier Hessian local norm. -/
#check (@_root_.ConvexAnalysis.betaCompatibility_bound_sign_reversal_iff :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (Q₁ : Set E₁) (K : ConvexCone ℝ E₂) (F : E₁ → ℝ) (β : ℝ) (ξ : E₁ → E₂),
    (∀ ⦃x : E₁⦄ (_ : x ∈ interior Q₁) (h : E₁),
      (3 * β * ‖h‖[F; x]) • (-vectorSecondDirectionalDerivative ξ x h) -
        vectorThirdDirectionalDerivative ξ x h ∈ K) ↔
      ∀ ⦃x : E₁⦄ (_ : x ∈ interior Q₁) (h : E₁),
        (3 * β * ‖h‖[F; x]) • (-vectorSecondDirectionalDerivative ξ x h) +
          vectorThirdDirectionalDerivative ξ x h ∈ K)

namespace IsBetaCompatibleWith

/-- A `β`-compatible map satisfies the sign-reversed pointwise cone-order bound from Theorem
5.4.6.1. -/
theorem compatibility_bound_sign_reversal
    {Q₁ : Set E₁} {K : ConvexCone ℝ E₂} {F : E₁ → ℝ} {β : NNReal} {ξ : E₁ → E₂}
    (hξ : IsBetaCompatibleWith Q₁ K F β ξ) {x : E₁} (hx : x ∈ interior Q₁) (h : E₁) :
    (3 * (β : ℝ) * ‖h‖[F; x]) • (-vectorSecondDirectionalDerivative ξ x h) +
        vectorThirdDirectionalDerivative ξ x h ∈ K := by
  exact _root_.ConvexAnalysis.IsBetaCompatibleWith.compatibility_bound_sign_reversal
    (_root_.IsBetaCompatibleWith.iff_canonical.mp hξ) hx h

end IsBetaCompatibleWith
