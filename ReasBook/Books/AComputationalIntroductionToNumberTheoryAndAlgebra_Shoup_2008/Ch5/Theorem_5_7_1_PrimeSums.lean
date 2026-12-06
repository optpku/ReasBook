/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Prime-reciprocal sum and Euler product over the primes up to `x` (Theorem 5.7.1 foundation)

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.3 ("Explicit
estimates"), Theorem 5.19, preserved here under its item label "Theorem 5.7.1": the explicit
two-sided bounds (iv) and (v) compare `∑_{p ≤ x} 1/p` and `∏_{p ≤ x} (1 - 1/p)` with
`log log x + A` and `B₁ / log x` respectively.

This foundation module owns the two concrete real-valued functions those clauses are about, so
that later items in §5.5 (and the explicit estimates of Theorem 5.7.1 itself) can import them
directly:

* `Nat.sumPrimeReciprocals x` is the source's `∑_{p ≤ x} 1/p`, realized as the finite sum of
  `1/p` over mathlib's canonical finset `Nat.primesLE ⌊x⌋₊` of primes up to `⌊x⌋₊` (the same
  cut used by `Chebyshev.theta_eq_sum_primesLE`);
* `Nat.prodOneSubPrimeReciprocal x` is the source's `∏_{p ≤ x} (1 - 1/p)`, realized as the
  finite product over the same finset.

Both are explicit non-`Prop` definitions with concrete bodies; only the unfolding lemmas are
proof obligations.
-/

namespace Nat

@[expose] public section

/-- Theorem 5.7.1 foundation: the source's `∑_{p ≤ x} 1/p`, the sum of the reciprocal primes
`p ≤ x`, spelled as the finite sum of `1/(p : ℝ)` over the canonical primes `p ≤ ⌊x⌋₊`. The cut
at `⌊x⌋₊` is the real-indexed reading of `p ≤ x` used throughout `Mathlib.NumberTheory.Chebyshev`
(for example `Chebyshev.theta_eq_sum_primesLE`). -/
noncomputable def sumPrimeReciprocals (x : ℝ) : ℝ :=
  ∑ p ∈ primesLE ⌊x⌋₊, (1 / (p : ℝ))

/-- The defining unfolding of `Nat.sumPrimeReciprocals`: it is the sum of `1/(p : ℝ)` over the
primes `p ≤ ⌊x⌋₊`. -/
theorem sumPrimeReciprocals_def (x : ℝ) :
    sumPrimeReciprocals x = ∑ p ∈ primesLE ⌊x⌋₊, (1 / (p : ℝ)) :=
  sorry

/-- Theorem 5.7.1 foundation: the source's `∏_{p ≤ x} (1 - 1/p)`, the Euler-type product of the
factors `1 - 1/p` over the primes `p ≤ x`, spelled as the finite product over the canonical
primes `p ≤ ⌊x⌋₊`. -/
noncomputable def prodOneSubPrimeReciprocal (x : ℝ) : ℝ :=
  ∏ p ∈ primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))

/-- The defining unfolding of `Nat.prodOneSubPrimeReciprocal`: it is the product of
`1 - 1/(p : ℝ)` over the primes `p ≤ ⌊x⌋₊`. -/
theorem prodOneSubPrimeReciprocal_def (x : ℝ) :
    prodOneSubPrimeReciprocal x = ∏ p ∈ primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) :=
  sorry

end

end Nat
