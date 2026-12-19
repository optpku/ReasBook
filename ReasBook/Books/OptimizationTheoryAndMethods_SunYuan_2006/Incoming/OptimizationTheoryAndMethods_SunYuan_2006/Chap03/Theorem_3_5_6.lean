/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_2_6
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_5_1
import ReasLib.Optimization.LineSearch.NegativeCurvature.Convergence

open Filter
open scoped Gradient InnerProduct Topology

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Theorem_3_5_6.lean
Theorem 3.5.6, first conclusion. For the negative-curvature direction method of Sun and
Yuan, assume `f` is twice continuously differentiable on the open domain `D` and the
initial level set `L(x₀) = {x ∈ D | f x ≤ f x₀}` is compact. The iterates stay in `D`,
both direction sequences are bounded, and the descent pairs and backtracking exponents
satisfy the prescribed conditions, including (3.5.30) and (3.5.31). Then `gₖᵀ sₖ → 0`.
-/
#check (_root_.negativeCurvatureDirectionMethod_gradientPairing_tendsto_zero :
    ∀ (D : Set E) (f : E → ℝ) (x s d : ℕ → E) (backtrackingExponent : ℕ → ℕ)
    (x₀ : E) (ρ γ : ℝ),
      IsOpen D →
      ContDiffOn ℝ 2 f D →
      IsCompact (negativeCurvatureLevelSet D f x₀) →
      (∀ k, x k ∈ D) →
      Bornology.IsBounded (Set.range s) →
      Bornology.IsBounded (Set.range d) →
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ →
      (∀ k, IsDescentPairAt f (x k) (s k) (d k)) →
      Tendsto (fun k ↦ inner ℝ (s k) (gradient f (x k))) atTop (nhds 0))

/- Theorem 3.5.6, second conclusion. Under the same hypotheses the curvature terms
`dₖᵀ Gₖ dₖ` tend to zero. -/
#check (_root_.negativeCurvatureDirectionMethod_curvature_tendsto_zero :
    ∀ (D : Set E) (f : E → ℝ) (x s d : ℕ → E) (backtrackingExponent : ℕ → ℕ)
    (x₀ : E) (ρ γ : ℝ),
      IsOpen D →
      ContDiffOn ℝ 2 f D →
      IsCompact (negativeCurvatureLevelSet D f x₀) →
      (∀ k, x k ∈ D) →
      Bornology.IsBounded (Set.range s) →
      Bornology.IsBounded (Set.range d) →
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ →
      (∀ k, IsDescentPairAt f (x k) (s k) (d k)) →
      Tendsto (fun k ↦ hessianQuadraticAt f (x k) (d k)) atTop (nhds 0))

/- The quadratic search path is `x + a • d + a² • s = x + a • (d + a • s)`.
The backtracking step at exponent `i` samples the path at `a = γ^i`. -/
#check (_root_.LineSearch.quadraticPath_eq_perturbedRay :
    ∀ (x s d : E) (a : ℝ),
    negativeCurvatureSearchPath x s d a = x + a • (d + a • s))

#check (_root_.LineSearch.quadraticTrialPoint_eq_searchPath :
    ∀ (x s d : E) (γ : ℝ) (i : ℕ),
    LineSearch.quadraticTrialPoint x s d γ i =
      negativeCurvatureSearchPath x s d (γ ^ i))

/- The run specification retains the update, sufficient decrease, and strict rejection
conditions of (3.5.30) and (3.5.31). -/
#check (_root_.IsNegativeCurvatureLineSearchSequence.iff :
    ∀ (f : E → ℝ) (x s d : ℕ → E) (backtrackingExponent : ℕ → ℕ)
    (x₀ : E) (ρ γ : ℝ),
    IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ ↔
      ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
        γ ∈ Set.Ioo (0 : ℝ) 1 ∧
        x 0 = x₀ ∧
        ∀ k,
          x (k + 1) =
            LineSearch.quadraticTrialPoint (x k) (s k) (d k) γ (backtrackingExponent k) ∧
            f (x (k + 1)) ≤
              f (x k) + ρ * (γ ^ (2 * backtrackingExponent k : ℕ)) *
                (inner ℝ (s k) (gradient f (x k)) +
                  (1 / 2 : ℝ) * hessianQuadraticAt f (x k) (d k)) ∧
            ∀ j < backtrackingExponent k,
              f (LineSearch.quadraticTrialPoint (x k) (s k) (d k) γ j) >
                f (x k) + ρ * (γ ^ (2 * j : ℕ)) *
                    (inner ℝ (s k) (gradient f (x k)) +
                      (1 / 2 : ℝ) * hessianQuadraticAt f (x k) (d k)))

end
