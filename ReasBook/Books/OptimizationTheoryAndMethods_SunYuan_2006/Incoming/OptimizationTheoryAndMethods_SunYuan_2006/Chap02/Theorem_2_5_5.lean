/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import SunYuanOptimizationTheoryMethods.Chapter02.InitialSublevelSet
import ReasLib.Optimization.LineSearch.Wolfe.UniformConvergence

open Filter
open scoped Gradient

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Theorem_2_5_5.lean
Chapter02 Theorem 2.5.5. Let `f : E → ℝ` on a real Hilbert space be bounded below, with
`∇ f y` the gradient of `f` at each point of the initial sublevel set
`initialSublevelSet f (x 0) = {y | f y ≤ f (x 0)}` and with `∇ f` uniformly continuous there.
If the iterates `x`, search directions `s`, and steplengths `α` satisfy the Wolfe–Powell
rule from Chapter02 Algorithm 2.5.3, then `‖∇ f (x k)‖ * cos θ k ⟶ 0` in (2.5.20),
where `θ k = InnerProductGeometry.angle (s k) (-∇ f (x k))`. -/
#check (_root_.LineSearch.Wolfe.gradientNorm_mul_cos_angle_tendsto_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x s : ℕ → E) (α : ℕ → ℝ) (ρ σ : ℝ)
    (h_bddBelow : BddBelow (Set.range f))
    (h_hasGradient : ∀ y ∈ initialSublevelSet f (x 0), HasGradientAt f (∇ f y) y)
    (h_gradUniform : UniformContinuousOn (∇ f) (initialSublevelSet f (x 0)))
    (h_update : ∀ k, x (k + 1) = x k + α k • s k)
    (h_descent : ∀ k, inner ℝ (∇ f (x k)) (s k) < 0)
    (h_wolfeStep :
      ∀ k,
        WolfePowellCondition
          (LineSearch.profile f (x k) (s k))
          (deriv (LineSearch.profile f (x k) (s k)))
          ρ σ (α k)),
    Tendsto
      (fun k : ℕ ↦
        ‖∇ f (x k)‖ * Real.cos (InnerProductGeometry.angle (s k) (-∇ f (x k))))
      atTop
      (nhds 0))

/- Under the same hypotheses, the signed ratio in (2.5.19),
`inner ℝ (∇ f (x k)) (s k) / ‖s k‖`, tends to zero. The angular expression
is the negative of this ratio by `LineSearch.norm_gradient_mul_cos_angle`.
The ray derivative is given by `HasGradientAt.deriv_lineSearchObjective_apply`.
The weak curvature clause gives the gradient-difference estimate in (2.5.21). -/
#check (_root_.LineSearch.Wolfe.normalized_directionalDerivative_tendsto_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x s : ℕ → E) (α : ℕ → ℝ) (ρ σ : ℝ)
    (h_bddBelow : BddBelow (Set.range f))
    (h_hasGradient : ∀ y ∈ initialSublevelSet f (x 0), HasGradientAt f (∇ f y) y)
    (h_gradUniform : UniformContinuousOn (∇ f) (initialSublevelSet f (x 0)))
    (h_update : ∀ k, x (k + 1) = x k + α k • s k)
    (h_descent : ∀ k, inner ℝ (∇ f (x k)) (s k) < 0)
    (h_wolfeStep :
      ∀ k,
        WolfePowellCondition
          (LineSearch.profile f (x k) (s k))
          (deriv (LineSearch.profile f (x k) (s k)))
          ρ σ (α k)),
    Tendsto (fun k : ℕ ↦ inner ℝ (∇ f (x k)) (s k) / ‖s k‖) atTop (nhds 0))
