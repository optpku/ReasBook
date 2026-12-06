/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_5
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic

/-!
# The sieve product and accuracy error of estimate (10.8)

This foundation module records the concrete real-valued product
`∏_{p ≤ s} (1 - 1/p)` and the remainder of estimate (10.8) against the `1`-inclusive rough count.
The source-facing Remark 10.3.13 target imports this module to state the exact decomposition without
asserting an accuracy bound.
-/

@[expose] public section

namespace Ch10

/-- The heuristic sieve product `∏_{p ≤ s} (1 - 1/p)` over the primes `p ≤ s` of estimate (10.8),
the predicted value of the `s`-rough probability `σ(m, s)`. It is the explicit real product over
the concrete prime list `Nat.primesLE s` of `Mathlib.NumberTheory.PrimeCounting`. -/
noncomputable def roughSieveProduct (s : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE s, (1 - (p : ℝ)⁻¹)

/-- Unfolding lemma for the heuristic product of estimate (10.8). -/
theorem roughSieveProduct_def (s : ℕ) :
    roughSieveProduct s = ∏ p ∈ Nat.primesLE s, (1 - (p : ℝ)⁻¹) :=
  sorry

/-- The sieve error of estimate (10.8): the difference between the `s`-rough probability
`σ(m, s) = (R(m, s) - 1) / (m - 1)` for a uniform draw from `{2, …, m}`, written through the
`1`-inclusive count `Ch10.roughNumberCount`, and the heuristic product `Ch10.roughSieveProduct s`.
It is the concrete quantity whose smallness makes (10.8) accurate. -/
noncomputable def sieveError (m s : ℕ) : ℝ :=
  ((roughNumberCount m s : ℝ) - 1) / ((m : ℝ) - 1) - roughSieveProduct s

/-- Unfolding lemma for the sieve error of estimate (10.8). -/
theorem sieveError_def (m s : ℕ) :
    sieveError m s =
      ((roughNumberCount m s : ℝ) - 1) / ((m : ℝ) - 1) - roughSieveProduct s :=
  sorry

/-- The heuristic product `∏_{p ≤ s} (1 - 1/p)` is antitone in the sieve bound: enlarging the
bound from `s` to `s'` multiplies by further factors `1 - 1/p ≤ 1`, so the predicted `s`-rough
probability does not increase. This is the order-theoretic form of the remark that the sieve
estimate becomes harder as `s` grows relative to `m`. -/
theorem roughSieveProduct_anti {s s' : ℕ} (h : s ≤ s') :
    roughSieveProduct s' ≤ roughSieveProduct s :=
  sorry

/-- The heuristic product `∏_{p ≤ s} (1 - 1/p)` is at most `1`, since it is a product of factors
in `[0, 1]` over the primes `p ≤ s`. -/
theorem roughSieveProduct_le_one (s : ℕ) : roughSieveProduct s ≤ 1 :=
  sorry

/-- The division form `1 - 1/p` of the vacuum probability of a prime `p` used in the sieve
product equals the rational form `(p - 1)/p`; for a prime `p` cast to `ℝ` this is a field
identity with nonzero denominator `p`. -/
theorem one_div_sub_eq_inv_sub_one {p : ℕ} (hp : Nat.Prime p) :
    1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p :=
  sorry

end Ch10
