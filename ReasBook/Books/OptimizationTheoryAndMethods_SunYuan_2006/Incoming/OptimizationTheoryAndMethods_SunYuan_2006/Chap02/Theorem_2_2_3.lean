/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.InnerProductSpace.PiL2
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_2_6
import ReasLib.Optimization.LineSearch.Accumulation

open Filter
open scoped Gradient Topology

section

variable {n : ℕ}

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Theorem_2_2_3.lean
Sun and Yuan, Optimization Theory and Methods (2006), Theorem 2.2.3.
The Algorithm 2.2.1 update `x (k + 1) = x k + α k • d k` ties the exact
line-search steps to the iterates. The conditions concern joint subsequential
limits of the iterates and directions.
-/
#check (_root_.LineSearch.accumulation_optimality_conditions :
    ∀ {D : Set (EuclideanSpace ℝ (Fin n))} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (_hD : IsOpen D)
    (_hC2 : ContDiffOn ℝ 2 f D)
    (_h_iterates : ∀ k : ℕ, x k ∈ D)
    (_h_exactLineSearch :
      ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (_h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (_h_gradientDirection_nonpos : ∀ k : ℕ, inner ℝ (∇ f (x k)) (d k) ≤ 0)
    {xBar dBar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (_hφ : StrictMono φ)
    (_hxBar : xBar ∈ D)
    (_hx_tendsto : Tendsto (x ∘ φ) atTop (nhds xBar))
    (_hd_tendsto : Tendsto (d ∘ φ) atTop (nhds dBar)),
    inner ℝ (∇ f xBar) dBar = 0 ∧
      0 ≤ inner ℝ dBar ((fderiv ℝ (∇ f) xBar) dBar))

#check (_root_.LineSearch.inner_gradient_eq_zero_of_tendsto :
    ∀ {D : Set (EuclideanSpace ℝ (Fin n))} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (_hD : IsOpen D)
    (_hC1 : ContDiffOn ℝ 1 f D)
    (_h_iterates : ∀ k : ℕ, x k ∈ D)
    (_h_exactLineSearch :
      ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (_h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (_h_gradientDirection_nonpos : ∀ k : ℕ, inner ℝ (∇ f (x k)) (d k) ≤ 0)
    {xBar dBar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (_hφ : StrictMono φ)
    (_hxBar : xBar ∈ D)
    (_hx_tendsto : Tendsto (x ∘ φ) atTop (nhds xBar))
    (_hd_tendsto : Tendsto (d ∘ φ) atTop (nhds dBar)),
    inner ℝ (∇ f xBar) dBar = 0)

#check (_root_.LineSearch.hessian_quadratic_nonneg_of_tendsto :
    ∀ {D : Set (EuclideanSpace ℝ (Fin n))} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (_hD : IsOpen D)
    (_hC2 : ContDiffOn ℝ 2 f D)
    (_h_iterates : ∀ k : ℕ, x k ∈ D)
    (_h_exactLineSearch :
      ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (_h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (_h_gradientDirection_nonpos : ∀ k : ℕ, inner ℝ (∇ f (x k)) (d k) ≤ 0)
    {xBar dBar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (_hφ : StrictMono φ)
    (_hxBar : xBar ∈ D)
    (_hx_tendsto : Tendsto (x ∘ φ) atTop (nhds xBar))
    (_hd_tendsto : Tendsto (d ∘ φ) atTop (nhds dBar)),
    0 ≤ inner ℝ dBar ((fderiv ℝ (∇ f) xBar) dBar))

end
