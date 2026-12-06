/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_6_RoughCount
public import Mathlib.Data.Real.Basic

/-!
# The expected trial-division count `κ(m, s)`

Source (Shoup, §10.3, Proposition 10.3.6): the expected number `κ(m, s)` of trial divisions
performed on a random integer between `2` and `m` by the trial-division phase of Algorithm RP, which
divides by the primes `p ≤ s` in turn and stops at the first prime divisor. The source computes

`κ(m, s) = 1 + ∑_{i=2}^{r} σ(m, p_{i-1})`

with `p₁, …, p_r` the primes up to `s`, where `q₁ = 1` and `q_i = σ(m, p_{i-1})` is the probability
that at least `i` trial divisions are performed.

This module owns that concrete cost datum as the explicit real expression
`kappaTrialDivision m s = 1 + ∑ p ∈ (primesLE s).filter (2 < p), roughCount m (p - 1) / (m - 1)`.
The single leading `1` is the source's `q₁`, the summand for a prime `p` is the source's `q_i` for
the preceding prime `p_{i-1} = p - 1`, and the ratio by `m - 1` turns the rough count into the
source's probability. The companion lemmas expose the unfolding and the nonnegativity of `κ`.
-/

@[expose] public section

open scoped BigOperators

namespace Ch10

/-- The expected number `κ(m, s)` of trial divisions performed on a random integer between `2` and
`m` against the primes `p ≤ s`, stopping at the first prime divisor. It is the explicit real
expression `1 + ∑ p ∈ (primesLE s).filter (2 < p), roughCount m (p - 1) / (m - 1)`: the leading `1`
is the source's `q₁` and the summand is the source's probability `q_i = σ(m, p_{i-1})` attached to
each prime `p ≤ s`. This is a concrete deterministic datum, not a random variable. -/
noncomputable def kappaTrialDivision (m s : ℕ) : ℝ :=
  (1 : ℝ) + ∑ p ∈ (Nat.primesLE s).filter (fun p ↦ 2 < p),
        ((roughCount m (p - 1) : ℕ) : ℝ) / ((m : ℝ) - 1)

/-- The defining unfolding of `kappaTrialDivision`: `κ(m, s)` is the source's chain
`1 + ∑_{i=2}^{r} σ(m, p_{i-1})`, read as the finset sum over the primes `p ≤ s` greater than `2` of
the ratio `roughCount m (p - 1) / (m - 1)`. -/
theorem kappaTrialDivision_def (m s : ℕ) :
    kappaTrialDivision m s =
      (1 : ℝ) + ∑ p ∈ (Nat.primesLE s).filter (fun p ↦ 2 < p),
            ((roughCount m (p - 1) : ℕ) : ℝ) / ((m : ℝ) - 1) :=
  sorry

/-- Nonnegativity of the trial-division cost: for a sampling range with at least one element
(`2 ≤ m`), the expected number of trial divisions is nonnegative. -/
theorem kappaTrialDivision_nonneg {m s : ℕ} (hm : 2 ≤ m) :
    0 ≤ kappaTrialDivision m s :=
  sorry

end Ch10
