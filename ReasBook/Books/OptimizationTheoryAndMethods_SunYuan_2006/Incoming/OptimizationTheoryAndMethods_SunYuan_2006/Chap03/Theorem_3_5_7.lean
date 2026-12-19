/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Optimization.Algorithms.NegativeCurvatureDirection
import ReasLib.Optimization.LineSearch.NegativeCurvature.Accumulation
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_5

open Filter
open scoped Gradient InnerProduct Topology

/- The quadratic negative-curvature line search uses descent pairs and a compact restricted
initial sublevel in the open twice continuously differentiable domain. The additional
inequalities (3.5.40)–(3.5.42) involve positive constants `c₁`, `c₂`, and `c₃`. The
`c₂` inequality bounds the curvature along `d k` by `c₂ * leastEigenvalueSeq k`. The
three conclusions below use their respective hypotheses from the source declarations.

The Euclidean Hessian matrix `hessianMatrixAt` represents the intrinsic operator
`hessianAt`. Along unit eigenvector directions, the Hessian quadratic values are the
corresponding eigenvalues. The negative gradient pairing bounds a positive multiple
of the squared gradient norm in the stationarity conclusion. -/

/- Under the descent and step-norm bounds, each subsequential limit is stationary. -/
#check (_root_.LineSearch.negativeCurvature_subseq_limit_hasFDerivAt_zero :
  ∀ {n : ℕ}
    (D : Set (NegativeCurvaturePoint n)) (f : NegativeCurvaturePoint n → ℝ)
    (x s d : ℕ → NegativeCurvaturePoint n)
    (backtrackingExponent : ℕ → ℕ) (x₀ : NegativeCurvaturePoint n) (ρ γ : ℝ)
    (_hD : IsOpen D) (_hC2 : ContDiffOn ℝ 2 f D)
    (_hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (_hx_mem : ∀ k, x k ∈ D)
    (_hs_bounded : Bornology.IsBounded (Set.range s))
    (_hd_bounded : Bornology.IsBounded (Set.range d))
    (_hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (_hDescentPair : ∀ k, IsDescentPairAt f (x k) (s k) (d k))
    (c₁ c₃ : ℝ) (_hc₁ : 0 < c₁) (_hc₃ : 0 < c₃)
    (_hStepNormLowerBound :
      ∀ k, c₃ * ‖gradient f (x k)‖ ≤ ‖s k‖)
    (_hDescentLowerBound :
      ∀ k, c₁ * ‖s k‖ * ‖gradient f (x k)‖ ≤ -inner ℝ (s k) (gradient f (x k)))
    {xStar : NegativeCurvaturePoint n} {φ : ℕ → ℕ}
    (_hφ : StrictMono φ) (_hxStar : Tendsto (x ∘ φ) atTop (nhds xStar)),
    IsStationaryPoint f xStar)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Theorem_3_5_7.lean
Under the least-eigenvalue and unit-eigenvector hypotheses, the Hessian at each
subsequential limit is positive semidefinite. -/
#check (_root_.LineSearch.negativeCurvature_subseq_limit_hessian_psd :
  ∀ {n : ℕ}
    (D : Set (NegativeCurvaturePoint n)) (f : NegativeCurvaturePoint n → ℝ)
    (x s d : ℕ → NegativeCurvaturePoint n)
    (backtrackingExponent : ℕ → ℕ) (x₀ : NegativeCurvaturePoint n) (ρ γ : ℝ)
    (_hD : IsOpen D) (_hC2 : ContDiffOn ℝ 2 f D)
    (_hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (_hx_mem : ∀ k, x k ∈ D)
    (_hs_bounded : Bornology.IsBounded (Set.range s))
    (_hd_bounded : Bornology.IsBounded (Set.range d))
    (_hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (_hDescentPair : ∀ k, IsDescentPairAt f (x k) (s k) (d k))
    (leastEigenvalueSeq : ℕ → ℝ)
    (_hLeastEigenvalue :
      ∀ k, IsLeast
        {μ : ℝ |
          Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
        (leastEigenvalueSeq k))
    (_hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (_hDirectionUnit : ∀ k, ‖d k‖ = 1)
    {xStar : NegativeCurvaturePoint n} {φ : ℕ → ℕ}
    (_hφ : StrictMono φ) (_hxStar : Tendsto (x ∘ φ) atTop (nhds xStar)),
    HasPositiveSemidefiniteHessianAt f xStar)

/- Under the unit-eigenvector hypotheses, zero is an eigenvalue of the intrinsic Hessian
at each subsequential limit. -/
#check (_root_.LineSearch.negativeCurvature_subseq_limit_hessian_hasEigenvalue_zero :
  ∀ {n : ℕ}
    (D : Set (NegativeCurvaturePoint n)) (f : NegativeCurvaturePoint n → ℝ)
    (x s d : ℕ → NegativeCurvaturePoint n)
    (backtrackingExponent : ℕ → ℕ) (x₀ : NegativeCurvaturePoint n) (ρ γ : ℝ)
    (_hD : IsOpen D) (_hC2 : ContDiffOn ℝ 2 f D)
    (_hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (_hx_mem : ∀ k, x k ∈ D)
    (_hs_bounded : Bornology.IsBounded (Set.range s))
    (_hd_bounded : Bornology.IsBounded (Set.range d))
    (_hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (_hDescentPair : ∀ k, IsDescentPairAt f (x k) (s k) (d k))
    (leastEigenvalueSeq : ℕ → ℝ)
    (_hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (_hDirectionUnit : ∀ k, ‖d k‖ = 1)
    {xStar : NegativeCurvaturePoint n} {φ : ℕ → ℕ}
    (_hφ : StrictMono φ) (_hxStar : Tendsto (x ∘ φ) atTop (nhds xStar)),
    Module.End.HasEigenvalue (hessianAt f xStar).toLinearMap 0)
