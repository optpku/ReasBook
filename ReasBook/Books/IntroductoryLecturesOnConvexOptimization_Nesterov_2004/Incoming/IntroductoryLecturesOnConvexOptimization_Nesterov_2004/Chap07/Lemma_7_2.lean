/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_20
import ReasLib.Analysis.Seminorm.ExtendedDual

open scoped Pointwise SupportFunction

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_2.lean
Lemma 7.2 bounds the real support value of `Aᵀ Q₂ = ∂f(0)` by the two radii times the
pulled-back dual norm `x ↦ ‖A x‖_*`. Monotonicity compares the support of `Q₂` with
those of the two closed balls. The outer radius is nonnegative because zero belongs to
the inner ball and hence to the outer ball. The positivity hypotheses for the relative
scale `α = γ₀ / γ₁` are recorded separately below.
-/
#check (@_root_.SupportFunction.primal_toReal_comp_dualNorm_bounds :
  ∀ {X : Type v} [AddCommGroup X] [Module ℝ X]
    {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : X →ₗ[ℝ] F) (Q2 : Set F) (p : Seminorm ℝ F) [Seminorm.IsNorm p]
    (γ₀ γ₁ : ℝ) (hγ₀_nonneg : 0 ≤ γ₀)
    (hQ2_lower : p.closedBall 0 γ₀ ⊆ Q2) (hQ2_upper : Q2 ⊆ p.closedBall 0 γ₁)
    (x : X),
    γ₀ * p.dualNorm (A x) ≤ (ξ[Q2] (A x)).toReal ∧
      (ξ[Q2] (A x)).toReal ≤ γ₁ * p.dualNorm (A x))

#check (@_root_.SupportFunction.support_function_primal_mono :
  ∀ {F : Type u} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Q1 Q2 : Set F}, Q1 ⊆ Q2 → ∀ u : F, ξ[Q1] u ≤ ξ[Q2] u)

/- A point of the nonempty set supplies a finite real lower bound. The equivalence
`bot_lt_iff_ne_bot` gives the source conclusion `ξ[Q] u ≠ ⊥` from strict inequality. -/
#check (@_root_.SupportFunction.bot_lt_support_function_primal :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Q : Set F), Q.Nonempty → ∀ u : F, (⊥ : EReal) < ξ[Q] u)

/- Evaluate the function equality at `u` by `congrFun` and take symmetry to obtain
`ξ[γ • Q] u = ξ[Q] (γ • u)`. Real bilinearity gives the transfer for every scalar. -/
#check (@_root_.SupportFunction.support_function_primal_comp_smul :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Q : Set F) (γ : ℝ), ξ[Q] ∘ (fun u : F ↦ γ • u) = ξ[γ • Q])

#check (@_root_.Seminorm.closedBall_zero_eq_smul_unitBall :
  ∀ {F : Type u} [AddCommGroup F] [Module ℝ F]
    (p : Seminorm ℝ F) [p.IsNorm] {γ : ℝ}, 0 ≤ γ → p.closedBall 0 γ = γ • p.closedBall 0 1)

#check (@_root_.SupportFunction.support_function_primal_unitBall_eq_dualNorm :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (p : Seminorm ℝ F) [p.IsNorm] (u : F), ξ[p.closedBall 0 1] u = (p.dualNorm u : EReal))

#check (@_root_.SupportFunction.support_function_primal_unitBall_toReal_eq_dualNorm :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (p : Seminorm ℝ F) [p.IsNorm] (u : F), (ξ[p.closedBall 0 1] u).toReal = p.dualNorm u)

#check (@_root_.SupportFunction.support_function_primal_closedBall_eq_mul_dualNorm :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (p : Seminorm ℝ F) [p.IsNorm] {γ : ℝ}, 0 ≤ γ →
      ∀ u : F, ξ[p.closedBall 0 γ] u = ((γ * p.dualNorm u : ℝ) : EReal))

-- Proof sketch: `0 < γ₀ ≤ γ₁` implies `0 < γ₁`, hence division by `γ₁` preserves order and gives
-- `0 < γ₀ / γ₁ ≤ 1`.
/-- The ratio `γ₀ / γ₁` is positive and at most `1`, which is the numerical content used for the
choice `α = γ₀ / γ₁` in the relative-scale condition. -/
theorem gammaRatio_pos_and_le_one {γ₀ γ₁ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₀γ₁ : γ₀ ≤ γ₁) :
    0 < γ₀ / γ₁ ∧ γ₀ / γ₁ ≤ 1 := by
  have hγ₁ : 0 < γ₁ := lt_of_lt_of_le hγ₀ hγ₀γ₁
  have hγ₁_ne : γ₁ ≠ 0 := hγ₁.ne'
  constructor
  · -- Positivity of the quotient is immediate from positivity of numerator and denominator.
    exact div_pos hγ₀ hγ₁
  · -- Rewrite division as multiplication by the nonnegative inverse of `γ₁`.
    calc
      γ₀ / γ₁ = γ₀ * γ₁⁻¹ := by
        rw [div_eq_mul_inv]
      _ ≤ γ₁ * γ₁⁻¹ := by
        exact mul_le_mul_of_nonneg_right hγ₀γ₁ (inv_nonneg.mpr hγ₁.le)
      _ = 1 := by
        rw [mul_inv_cancel₀ hγ₁_ne]
