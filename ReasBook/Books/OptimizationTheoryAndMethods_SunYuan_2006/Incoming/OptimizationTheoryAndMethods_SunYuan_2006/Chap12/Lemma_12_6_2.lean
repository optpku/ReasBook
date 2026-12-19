/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.InnerProductSpace.Adjoint
import ReasLib.Analysis.Normed.Operator.LowerBound
import ReasLib.Optimization.EqualityConstrained.SQPResidual

open Filter

section

variable {Point Multiplier : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [FiniteDimensional ℝ Point]
variable [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier]
variable [FiniteDimensional ℝ Multiplier]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap12/Lemma_12_6_2.lean
Lemma 12.6.2, equation (12.6.12), gives an eventual uniform lower bound on the L² norm
of the stacked second-order-correction residual `(P_k (B_k d), A(x_k)ᵀ d)`.
Here `P_k` is orthogonal projection onto the kernel of the adjoint Jacobian.
-/
#check (_root_.EqualityConstrained.exists_eventually_sqp_residual_lower_bound :
  ∀ (x : ℕ → Point)
    (xStar : Point)
    (A : Point → Multiplier →L[ℝ] Point)
    (B : ℕ → Point →L[ℝ] Point)
    (_ : Tendsto x atTop (nhds xStar))
    (_ : ContinuousAt A xStar)
    (_ : Function.Injective (A xStar))
    (_ : EqualityConstrained.HasUniformModelBounds x A B),
    ∃ η : ℝ,
      0 < η ∧
        ∃ K : ℕ,
          ∀ ⦃k : ℕ⦄ (_hk : K ≤ k) (d : Point),
            η * ‖d‖ ≤
              ‖WithLp.toLp 2
                  ((((A (x k)).adjoint.ker).starProjection (B k d),
                    (A (x k)).adjoint d))‖)

#check (_root_.ContinuousLinearMap.half_mul_norm_le_of_norm_sub_le :
  ∀ (S T : Multiplier →L[ℝ] Point)
    {γ0 : ℝ}
    (_ : 0 < γ0)
    (_ : ∀ y : Multiplier, γ0 * ‖y‖ ≤ ‖T y‖)
    (_ : ‖S - T‖ ≤ γ0 / 2),
    ∀ y : Multiplier, (γ0 / 2) * ‖y‖ ≤ ‖S y‖)

#check (_root_.ContinuousLinearMap.mul_norm_le_norm_adjoint_of_mem_range :
  ∀ (A : Multiplier →L[ℝ] Point)
    {γ : ℝ}
    (_ : 0 < γ)
    (_ : ∀ y : Multiplier, γ * ‖y‖ ≤ ‖A y‖),
    ∀ ⦃w : Point⦄, w ∈ A.range → γ * ‖w‖ ≤ ‖A.adjoint w‖)

#check (_root_.ContinuousLinearMap.mul_norm_sub_starProjection_ker_adjoint_le :
  ∀ (A : Multiplier →L[ℝ] Point)
    {γ : ℝ}
    (_ : 0 < γ)
    (_ : ∀ y : Multiplier, γ * ‖y‖ ≤ ‖A y‖),
    ∀ d : Point,
      γ * ‖d - ((A.adjoint.ker).starProjection d)‖ ≤ ‖A.adjoint d‖)

end
