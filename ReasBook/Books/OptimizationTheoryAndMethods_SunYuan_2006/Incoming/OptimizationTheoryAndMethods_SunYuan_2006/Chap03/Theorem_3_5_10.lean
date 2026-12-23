/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_10
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_10.Scaling

-- Without boundedness, both limits can fail for the same run.
#check @SunYuan.WolfeExample.unbounded_counterexample

noncomputable section
open Filter
open scoped Topology
section NegativeCurvatureDirectionMethod
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- S-010-L66
#check @_root_.BoundedWolfePairSequence.firstOrderPairing_tendsto_zero
example {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ}
    {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact {y : E | y ∈ D ∧ f y ≤ f x₀})
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    Tendsto (fun k ↦ inner ℝ (s k) (gradient f (x k))) atTop (𝓝 0) := by
  apply _root_.BoundedWolfePairSequence.firstOrderPairing_tendsto_zero <;> assumption

-- S-010-L78
#check @_root_.BoundedWolfePairSequence.hessianQuadratic_tendsto_zero
example {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ}
    {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact {y : E | y ∈ D ∧ f y ≤ f x₀})
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    Tendsto (fun k ↦ hessianQuadraticAt f (x k) (d k)) atTop (𝓝 0) := by
  apply _root_.BoundedWolfePairSequence.hessianQuadratic_tendsto_zero <;> assumption

end NegativeCurvatureDirectionMethod
end
