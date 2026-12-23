/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_6
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_9.Goldfarb

import ReasLib.Optimization.LineSearch.NegativeCurvature.Convergence

open Filter
open scoped Gradient InnerProduct Topology

section NegativeCurvatureDirectionMethod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Domain sampling pass:
-- * primary domain: smooth unconstrained optimization with negative-curvature backtracking
--   line search on a real Hilbert space;
-- * sampled owner declarations in this domain:
--   `negativeCurvatureLevelSet` and `IsNegativeCurvatureLineSearchSequence` from
--   `Theorem_3_5_6`,
--   and `IsDescentPairAt.inner_left_nonpos` / `IsDescentPairAt.hessianQuadratic_nonpos` from
--   `Definition_3_5_1`;
-- * owner abstraction used here: the canonical sequence owner from `Theorem_3_5_6`;
-- * primitive data added by Theorem 3.5.8: only the quantitative bounds `(3.5.47)` and
--   `(3.5.48)`;
-- * derived API: the two norm-convergence consequences `s_k → 0` and `d_k → 0`.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Theorem_3_5_8.lean
Theorem 3.5.8 (1). In a real Hilbert space, assume `f` has two continuous derivatives
on the open set `D` and the initial level set `{x ∈ D | f x ≤ f x₀}` is compact.
The negative-curvature backtracking run stays in `D` and has bounded direction sequences
and a descent pair at each iterate. The quantitative bound (3.5.47) implies `s_k → 0`.
-/
#check (_root_.LineSearch.negativeCurvature_descentDirection_tendsto_zero :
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
      ∀ c₁ : ℝ, 0 < c₁ →
        (∀ k, c₁ * ‖s k‖ ^ 2 ≤ -inner ℝ (s k) (gradient f (x k))) →
        Tendsto s atTop (nhds 0))

/- Theorem 3.5.8 (2). Under the same run assumptions, the quantitative Hessian bound
(3.5.48) implies `d_k → 0`. -/
#check (_root_.LineSearch.negativeCurvature_curvatureDirection_tendsto_zero :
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
      ∀ c₂ : ℝ, 0 < c₂ →
        (∀ k, hessianQuadraticAt f (x k) (d k) ≤ -c₂ * ‖d k‖ ^ 2) →
        Tendsto d atTop (nhds 0))

end NegativeCurvatureDirectionMethod

-- For the step (3.5.44) of the second-order Armijo algorithm.
#check @Goldfarb.Run.directions_tendsto_zero
