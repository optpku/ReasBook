/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr

/-!
# Remark 15.5.4: minimizing the `S₁` branch of the quadratic sieve cost

Shoup, §15.4.2 *The quadratic sieve algorithm*, Remark 15.5.4. With `μ := log y`,
`A := (1/4) log n · log log n`, `S₁ := A/μ + μ` and `S₂ := 3μ`, one has that `S₁` is
minimized at `μ = A^{1/2}`. At that value `S₁ = 2A^{1/2}` and `S₂ = 3A^{1/2} > S₁`, so
`μ = A^{1/2}` lies above the optimal value of `μ` for `max{S₁, S₂}`.
-/

open Set

public section

namespace Ch15

/-- `S₁ = A/μ + μ`, the first branch of the quadratic sieve cost model. -/
noncomputable def quadraticSieveS1 (μ A : ℝ) : ℝ :=
  A / μ + μ

/-- `S₂ = 3μ`, the second branch of the quadratic sieve cost model. -/
noncomputable def quadraticSieveS2 (μ : ℝ) : ℝ :=
  3 * μ

/-- Unfolding of the first branch: `S₁ μ A = A/μ + μ`. -/
theorem quadraticSieveS1_apply (μ A : ℝ) :
    quadraticSieveS1 μ A = A / μ + μ :=
  sorry

/-- The `o(1)`-free quadratic sieve exponent model: with `μ = log y` and
`A = (1/4) log n · log log n`, the quantity `max{S₁, S₂} = max (A/μ + μ) (3μ)`. The first branch
`A/μ + μ` has coefficient `1` on `μ`, unlike the Chapter 15.2 model `Ch15.smoothnessCost`. -/
noncomputable def quadraticSieveCost (μ A : ℝ) : ℝ :=
  max (A / μ + μ) (3 * μ)

/-- Unfolding of the quadratic sieve cost model:
`quadraticSieveCost μ A = max (A/μ + μ) (3μ)`. -/
theorem quadraticSieveCost_apply (μ A : ℝ) :
    quadraticSieveCost μ A = max (A / μ + μ) (3 * μ) :=
  sorry

/-- Bound interface: the cost is at most `K` exactly when both branches are at most `K`. -/
theorem quadraticSieveCost_le_iff {K μ A : ℝ} :
    quadraticSieveCost μ A ≤ K ↔ A / μ + μ ≤ K ∧ 3 * μ ≤ K :=
  sorry

/-- Unfolding of the second branch: `S₂ μ = 3μ`. -/
theorem quadraticSieveS2_apply (μ : ℝ) :
    quadraticSieveS2 μ = 3 * μ :=
  sorry

/-- The two branches assemble into the quadratic sieve cost model:
`max{S₁, S₂} = quadraticSieveCost μ A`. -/
theorem quadraticSieveCost_eq_max_s1_s2 (μ A : ℝ) :
    quadraticSieveCost μ A = max (quadraticSieveS1 μ A) (quadraticSieveS2 μ) :=
  sorry

/-- **Remark 15.5.4 (1).** The branch `S₁ = A/μ + μ` is minimized over `μ > 0` at
`μ = A^{1/2}`. -/
theorem quadraticSieveS1_isMinOn_sqrt {A : ℝ} (hA : 0 < A) :
    IsMinOn (fun μ : ℝ ↦ quadraticSieveS1 μ A) (Ioi 0) (Real.sqrt A) :=
  sorry

/-- **Remark 15.5.4 (2).** At `μ = A^{1/2}` one has `S₁ = 2A^{1/2}`. -/
theorem quadraticSieveS1_sqrt_value {A : ℝ} (hA : 0 < A) :
    quadraticSieveS1 (Real.sqrt A) A = 2 * Real.sqrt A :=
  sorry

/-- **Remark 15.5.4 (3).** At `μ = A^{1/2}`, the second branch is `S₂ = 3A^{1/2}`. -/
theorem quadraticSieveS2_sqrt_value {A : ℝ} (hA : 0 < A) :
    quadraticSieveS2 (Real.sqrt A) = 3 * Real.sqrt A :=
  sorry

/-- **Remark 15.5.4 (4).** At `μ = A^{1/2}` the second branch strictly exceeds the first,
`S₁ = 2A^{1/2} < 3A^{1/2} = S₂`, so `μ = A^{1/2}` is a bit larger than the optimum. -/
theorem quadraticSieveS2_gt_s1_at_sqrt {A : ℝ} (hA : 0 < A) :
    quadraticSieveS1 (Real.sqrt A) A < quadraticSieveS2 (Real.sqrt A) :=
  sorry

/-- For `μ ≤ A^{1/2}` the branch `S₁ = A/μ + μ` is decreasing, as used in the monotonicity
argument locating the optimum of `max{S₁, S₂}`. -/
theorem quadraticSieveS1_antitone_on_Ioc_sqrt {A : ℝ} (hA : 0 ≤ A) :
    AntitoneOn (fun μ : ℝ ↦ quadraticSieveS1 μ A) (Ioc 0 (Real.sqrt A)) :=
  sorry

/-- The branch `S₂ = 3μ` is always increasing on `μ > 0`. -/
theorem quadraticSieveS2_monotoneOn :
    MonotoneOn (fun μ : ℝ ↦ quadraticSieveS2 μ) (Ioi 0) :=
  sorry

end Ch15
