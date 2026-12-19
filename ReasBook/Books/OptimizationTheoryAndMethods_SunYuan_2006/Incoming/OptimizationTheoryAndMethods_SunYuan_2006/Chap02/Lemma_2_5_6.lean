/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import ReasLib.Optimization.LineSearch.Wolfe.Decrease
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

open scoped Gradient

universe u

-- Domain sampling: this is a source-facing single-step Wolfe-Powell decrease estimate in smooth
-- line search. The owner abstractions in this domain are the Chapter 2 ray profile
-- `lineSearchObjective`, the Chapter 2 one-dimensional Wolfe owner `WolfePowellCondition`,
-- mathlib's gradient predicate `HasGradientAt`, and mathlib's setwise Lipschitz owner
-- `LipschitzOnWith`. Primitive data for the present statement are the endpoint memberships in `D`,
-- the genuine-gradient witness for `∇ f` on `D`, the Lipschitz bound on `∇ f`, and the
-- descent/Wolfe inequalities; the derivative profile
-- `α ↦ inner ℝ (∇ f (xk + α • dk)) dk` is the bridge layer from the ambient function `f` to the
-- one-dimensional Wolfe condition.

/- Setwise Lipschitz control of the gradient at the endpoints of a positive trial
step bounds the directional slope increase by `M * αk * ‖dk‖^2`. -/
#check (_root_.LineSearch.Wolfe.inner_gradient_sub_le_step_mul_norm_sq :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
    [CompleteSpace Point]
    (D : Set Point) (f : Point → ℝ)
    (xk dk : Point) (αk M : ℝ)
    (hxk : xk ∈ D)
    (hxαk : xk + αk • dk ∈ D)
    (hM : 0 < M)
    (h_gradLipschitz : LipschitzOnWith ⟨M, le_of_lt hM⟩ (∇ f) D)
    (hαk : 0 < αk),
    inner ℝ (∇ f (xk + αk • dk) - ∇ f xk) dk ≤ M * αk * ‖dk‖ ^ (2 : ℕ))

/- Wolfe–Powell curvature and the endpoint Lipschitz estimate bound the accepted
step length from below. -/
#check (_root_.LineSearch.Wolfe.step_lower_bound_of_powell :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
    [CompleteSpace Point]
    (D : Set Point) (f : Point → ℝ)
    (xk dk : Point) (αk ρ σ M : ℝ)
    (hxk : xk ∈ D)
    (hxαk : xk + αk • dk ∈ D)
    (hM : 0 < M)
    (h_gradLipschitz : LipschitzOnWith ⟨M, le_of_lt hM⟩ (∇ f) D)
    (h_descent : inner ℝ (∇ f xk) dk < 0)
    (h_wolfe :
      WolfePowellCondition
        (LineSearch.profile f xk dk)
        (fun α ↦ inner ℝ (∇ f (xk + α • dk)) dk)
        ρ σ αk),
    ((1 - σ) / M) * (-(inner ℝ (∇ f xk) dk) / ‖dk‖ ^ (2 : ℕ)) ≤ αk)

/- Squaring the cosine identity rewrites the normalized directional derivative
as the squared gradient norm times the squared cosine. -/
#check (_root_.LineSearch.sq_gradient_inner_div_norm_eq_norm_sq_mul_cos_sq :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
    [CompleteSpace Point]
    (f : Point → ℝ) (xk dk : Point),
    (-(inner ℝ (∇ f xk) dk) / ‖dk‖) ^ (2 : ℕ) =
      ‖∇ f xk‖ ^ (2 : ℕ) *
        (Real.cos (InnerProductGeometry.angle dk (-(∇ f xk)))) ^ (2 : ℕ))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Lemma_2_5_6.lean
Chapter02 Lemma 2.5.6: let `f : Point → ℝ` be defined on a domain `D`, continuously
differentiable on `D`, meaning that `∇ f y` is the genuine gradient of `f` at each `y ∈ D`, and
suppose this gradient is `M`-Lipschitz on `D` with `M > 0`. If `xk ∈ D`, the accepted trial point
`xk + αk • dk` also lies in `D`, and `αk` satisfies the Wolfe-Powell rule `(2.5.3), (2.5.7)`
along the descent direction `dk`, then
`f xk - f (xk + αk • dk) ≥ ((ρ * (1 - σ)) / M) * ‖gradient f xk‖^2 *
  (Real.cos (InnerProductGeometry.angle dk (-gradient f xk)))^2`. -/
#check (_root_.LineSearch.Wolfe.decrease_ge_gradient_norm_sq_mul_cos_sq :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
    [CompleteSpace Point]
    (D : Set Point) (f : Point → ℝ)
    (xk dk : Point) (αk ρ σ M : ℝ)
    (hxk : xk ∈ D)
    (hxαk : xk + αk • dk ∈ D)
    (hM : 0 < M)
    (h_hasGradientOnD : ∀ y ∈ D, HasGradientAt f (∇ f y) y)
    (h_gradLipschitz : LipschitzOnWith ⟨M, le_of_lt hM⟩ (∇ f) D)
    (h_descent : inner ℝ (∇ f xk) dk < 0)
    (h_wolfe :
      WolfePowellCondition
        (LineSearch.profile f xk dk)
        (fun α ↦ inner ℝ (∇ f (xk + α • dk)) dk)
        ρ σ αk),
    f xk - f (xk + αk • dk) ≥
      ((ρ * (1 - σ)) / M) * ‖∇ f xk‖ ^ (2 : ℕ) *
        (Real.cos (InnerProductGeometry.angle dk (-(∇ f xk)))) ^ (2 : ℕ))
