/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Exercise 15.2.7 (foundation): the `o(1)`-free exponent model of (15.5)

After (15.5) the expected running time of the §15.2 discrete-logarithm algorithm is bounded by
`exp[(1 + o(1)) · max{S₁, S₂}]` with `μ := log y`, `A := log p · log log p`,
`S₁ := A/μ + 2μ` and `S₂ := 3μ`. Dropping the `o(1)` factor leaves the single real-valued
quantity `smoothnessCost μ A = max (A/μ + 2μ) (3μ)`, which this module owns together with its
unfolding, its square in the `S₁` branch, and its bound interface.
-/

public section

namespace Ch15

/-- The `o(1)`-free exponent model: with `μ = log y` and `A = log p log log p`, the quantity
`max{S₁, S₂} = max (A/μ + 2μ) (3μ)` whose minimization chooses the smoothness parameter `y`. -/
noncomputable def smoothnessCost (μ A : ℝ) : ℝ :=
  max (A / μ + 2 * μ) (3 * μ)

/-- Unfolding of the cost model: `smoothnessCost μ A = max (A/μ + 2μ) (3μ)`. -/
theorem smoothnessCost_apply (μ A : ℝ) :
    smoothnessCost μ A = max (A / μ + 2 * μ) (3 * μ) :=
  sorry

/-- Near the optimum `μ = √(A/2)` the square of the cost is that of the `S₁` branch. -/
theorem smoothnessCost_sq {μ A : ℝ} (hA : 0 ≤ A) (hμ : 0 < μ) :
    smoothnessCost μ A ^ 2 = (A / μ + 2 * μ) ^ 2 :=
  sorry

/-- Bound interface: the cost is at most `K` exactly when both branches are. -/
theorem smoothnessCost_max_le {K μ A : ℝ} :
    smoothnessCost μ A ≤ K ↔ A / μ + 2 * μ ≤ K ∧ 3 * μ ≤ K :=
  sorry

end Ch15

end
