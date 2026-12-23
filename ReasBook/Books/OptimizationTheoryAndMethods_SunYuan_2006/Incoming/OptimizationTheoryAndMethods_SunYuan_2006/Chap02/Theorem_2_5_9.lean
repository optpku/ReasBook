/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_9
import Mathlib.Tactic.Recall

open Filter
open scoped Gradient
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable
  (f : E → ℝ) (x g d : ℕ → E) (α : ℕ → ℝ)
  (τ σ γ c1 c2 : ℝ) (M : ℕ) (m exp : ℕ → ℕ)

-- S-005-L978
#check @_root_.nonmonotoneArmijoLineSearch_accumulationPoint_stationary
example (grad : E → E)
    (h_compact : IsCompact (initialSublevelSet f (x 0)))
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f (x 0), HasGradientVectorAt f (grad y) y)
    (h_iterateGradient :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          HasGradientVectorAt f (g k) (x k))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    {xBar : E} {φ : ℕ → ℕ}
    (h_gradUniform : UniformContinuousOn grad (initialSublevelSet f (x 0)))
    (hφ : StrictMono φ)
    (h_tendsto : Tendsto (x ∘ φ) atTop (nhds xBar)) :
    IsStationaryPoint f xBar := by
  apply _root_.nonmonotoneArmijoLineSearch_accumulationPoint_stationary (c1 := c1) (c2 := c2) (d := d) <;> assumption

end
