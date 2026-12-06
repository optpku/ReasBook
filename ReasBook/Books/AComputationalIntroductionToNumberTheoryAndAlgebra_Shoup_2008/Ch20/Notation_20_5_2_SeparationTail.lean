/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Separation tail weights

The tail weights `P[Lᵢⱼ ≥ n] = 2 ^ (-(n - 1))` used in the final step of the proof of Theorem 20.7,
together with their finite sums, convergence, and total mass `2`.
-/

open Filter

public section

namespace EdFComplexity

/-- The tail weight `P[Lᵢⱼ ≥ n] = 2 ^ (-(n - 1))` for `i ≠ j` at `n ≥ 1`, written as
`(1/2) ^ (n - 1)`. At `n = 1` this is `1`, and each further step halves it. -/
noncomputable def separationTail (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n - 1)

/-- The finite sums `Σ_{n = 1}^{R} P[Lᵢⱼ ≥ n]` of the tail weights are
`2 - 2 ^ (1 - R)`: starting from `R = 1`, each added term halves the remaining gap to the
limit `2`. -/
theorem sum_range_separationTail (R : ℕ) (hR : 0 < R) :
    (∑ n ∈ Finset.Icc 1 R, separationTail n) = 2 - (2 : ℝ) ^ (1 - (R : ℤ)) :=
  sorry

/-- The tail weight at `n ≥ 1` is the real power `2 ^ (1 - n)` at which the source states
`P[Lᵢⱼ ≥ n] = 2 ^ (-(n - 1))`. -/
theorem separationTail_eq_zpow (n : ℕ) (hn : 0 < n) :
    separationTail n = (2 : ℝ) ^ (1 - (n : ℤ)) :=
  sorry

/-- The truncated sums of the tail weights converge to `2`, i.e.
`E[Lᵢⱼ] = Σ_{n ≥ 1} P[Lᵢⱼ ≥ n] = 2` for the off-diagonal comparisons `i ≠ j`. -/
theorem tendsto_sum_separationTail :
    Tendsto (fun R : ℕ ↦ ∑ n ∈ Finset.Icc 1 R, separationTail n) atTop (nhds 2) :=
  sorry

/-- The total mass of the tail weights is `2`:
`Σ_{n ≥ 1} P[Lᵢⱼ ≥ n] = Σ_{m ≥ 0} (1/2) ^ m = 2`, the tail identity
`E[Lᵢⱼ] = 2` applied to every off-diagonal pair `i ≠ j`. -/
theorem tsum_separationTail : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 :=
  sorry

/-- The source's tail identity `E[Lᵢⱼ] = Σ_{n ≥ 1} P[Lᵢⱼ ≥ n] = 2` in terms of
`separationTail`. -/
theorem separationTail_tsum_eq_two :
    (∑' n : ℕ, separationTail (n + 1)) = 2 :=
  sorry

/-- The expected off-diagonal separation contribution `Σ_{i ≠ j} E[Lᵢⱼ]` for `r` distinct
irreducible factors, namely `r (r - 1)` ordered pairs each contributing `E[Lᵢⱼ] = 2`, i.e.
`2 r (r - 1)`. -/
noncomputable def offDiagExpectation (r : ℕ) : ℝ :=
  2 * ((r : ℝ) * ((r : ℝ) - 1))

/-- The off-diagonal sum `offDiagExpectation r` is exactly `2 r (r - 1)`, the source's
`Σ_{i ≠ j} E[Lᵢⱼ] = 2 r (r - 1)`. -/
theorem offDiagExpectation_eq_two_mul_pairCount (r : ℕ) :
    offDiagExpectation r = 2 * ((r : ℝ) * ((r : ℝ) - 1)) :=
  sorry

end EdFComplexity
