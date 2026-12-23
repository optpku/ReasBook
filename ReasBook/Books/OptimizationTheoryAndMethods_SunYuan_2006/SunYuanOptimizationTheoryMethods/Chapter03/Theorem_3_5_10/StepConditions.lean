/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_6

noncomputable section

section NegativeCurvatureDirectionMethod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The derivative of the second-order search path paired with `gradient f` at the point
`negativeCurvatureSearchPath x s d a`. -/
def negativeCurvaturePathSlope (f : E → ℝ) (x s d : E) (a : ℝ) : ℝ :=
  inner ℝ (d + (2 * a) • s) (gradient f (negativeCurvatureSearchPath x s d a))

/-- The initial quadratic coefficient `2 g_kᵀ s_k + d_kᵀ G_k d_k` appearing in the
second-order Taylor model for the negative curvature search path. -/
def negativeCurvatureInitialCurvature (f : E → ℝ) (x s d : E) : ℝ :=
  2 * inner ℝ s (gradient f x) + hessianQuadraticAt f x d

/-- A source-faithful encoding of the second-order step conditions `(3.5.50)`-`(3.5.52)` for
the negative curvature direction method, together with the quantitative control on `s_k`
and a bound on the lengths of the negative-curvature directions. -/
structure IsBoundedNegativeCurvatureDirectionSequenceOn
    (f : E → ℝ) (D : Set E) (x₀ : E) (x s d : ℕ → E) (α : ℕ → ℝ)
    (ρ σ : ℝ) : Prop where
  start_eq : x 0 = x₀
  mem_domain : ∀ k, x k ∈ D
  rho_mem_Ioo : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)
  sigma_mem_Ioo : σ ∈ Set.Ioo (0 : ℝ) 1
  step_size_pos : ∀ k, 0 < α k
  step_eq : ∀ k, x (k + 1) = negativeCurvatureSearchPath (x k) (s k) (d k) (α k)
  descent_pair : ∀ k, IsDescentPairAt f (x k) (s k) (d k)
  gradient_step : ∀ k, s k = -gradient f (x k)
  descent_control :
    ∃ c₁ : ℝ,
      0 < c₁ ∧
        ∀ k, c₁ * ‖s k‖ ^ (2 : ℕ) ≤ -inner ℝ (s k) (gradient f (x k))
  direction_bound : ∀ k, ‖d k‖ ≤ 1
  sufficient_decrease :
    ∀ k,
      f (x (k + 1)) ≤
        f (x k) +
          (ρ / 2) * (α k) ^ (2 : ℕ) *
            negativeCurvatureInitialCurvature f (x k) (s k) (d k)
  curvature_condition :
    ∀ k,
      σ * (inner ℝ (d k) (gradient f (x k)) +
          α k * negativeCurvatureInitialCurvature f (x k) (s k) (d k)) ≤
        negativeCurvaturePathSlope f (x k) (s k) (d k) (α k)

/-- Specialization to normalized negative-curvature directions. -/
structure IsNegativeCurvatureDirectionSequenceOn
    (f : E → ℝ) (D : Set E) (x₀ : E) (x s d : ℕ → E) (α : ℕ → ℝ)
    (ρ σ : ℝ) : Prop
    extends IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ where
  direction_unit : ∀ k, ‖d k‖ = 1

end NegativeCurvatureDirectionMethod
