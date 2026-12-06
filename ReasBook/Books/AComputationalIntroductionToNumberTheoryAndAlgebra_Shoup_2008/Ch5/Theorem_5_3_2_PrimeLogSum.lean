/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

/-!
# The weighted prime sum `∑_{p ≤ x} (log p)/p` (Theorem 5.3.2 foundation)

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.3 ("Mertens'
theorem"), Theorem 5.11, preserved under its item label "Theorem 5.3.2":
`∑_{p ≤ x} (log p)/p = log x + O(1)`.

This foundation module owns the concrete summatory datum `Nat.sumPrimeLogDiv x`, the sum
`∑_{p ≤ x} (log p)/p` over the canonical finset `Nat.primesLE ⌊x⌋₊` of primes `p ≤ ⌊x⌋₊`
(the same real-indexed cut as `Chebyshev.theta_eq_sum_primesLE` and `Nat.sumPrimeReciprocals`).
It is deliberately not `Chebyshev.theta`, whose summand is `log p` rather than `(log p)/p`.

Only the unfolding lemma is a proof obligation; the function body is explicit.
-/

@[expose] public section

namespace Nat

/-- Theorem 5.3.2 foundation: the source's `∑_{p ≤ x} (log p)/p`, the sum of `(log p)/p` over the
primes `p ≤ x`, spelled as the finite sum over the canonical primes `p ≤ ⌊x⌋₊`. -/
noncomputable def sumPrimeLogDiv (x : ℝ) : ℝ :=
  ∑ p ∈ primesLE ⌊x⌋₊, Real.log p / (p : ℝ)

/-- The defining unfolding of `Nat.sumPrimeLogDiv`: it is the sum of `(log p)/p` over the primes
`p ≤ ⌊x⌋₊`. -/
theorem sumPrimeLogDiv_def (x : ℝ) :
    sumPrimeLogDiv x = ∑ p ∈ primesLE ⌊x⌋₊, Real.log p / (p : ℝ) :=
  rfl

end Nat
