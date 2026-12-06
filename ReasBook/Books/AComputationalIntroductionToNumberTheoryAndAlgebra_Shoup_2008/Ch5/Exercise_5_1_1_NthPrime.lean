/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Chebyshev

/-!
# Exercise 5.1.1: the `n`th prime grows like `n log n`

Source (Shoup, §5.1, Exercise 5.1): for each positive integer `n`, let `pₙ` denote the
`n`th prime; show that `pₙ = Θ(n log n)`. The book's `Θ` is the two-sided asymptotic order
of §3.1, whose canonical owner in mathlib is `Asymptotics.IsTheta`, written `f =Θ[atTop] g`
for real-valued functions of a real variable.

This module is the reusable foundation of that result. The book's `pₙ` is mathlib's canonical
`n`th prime `Nat.nth Nat.Prime n` (0-indexed; the shift by one between the book's 1-indexing
and the 0-indexing of `Nat.nth` is invisible to asymptotic order), and the book's `n log n`
is the function `fun n : ℕ ↦ (n : ℝ) * Real.log n` of the index. The main theorem
`Nat.nth_prime_isTheta_nat_mul_log` is the two-sided order statement from which the two
one-sided `Asymptotics.IsBigO` projections and the explicit-constant eventual estimate are
read off.

The declarations use the qualified mathlib names `Asymptotics.IsTheta`, `Asymptotics.IsBigO`,
and `Asymptotics.IsBigOWith`; no item-local notation is introduced.
-/

@[expose] public section

open Filter Real

namespace Nat

/-- Exercise 5.1.1: for each positive integer `n`, the `n`th prime `pₙ` satisfies
`pₙ = Θ(n log n)`. The book's `pₙ` is the canonical `n`th prime `Nat.nth Nat.Prime n` and the
book's `n log n` is the function `fun n : ℕ ↦ (n : ℝ) * log n` of the index, so this reads as
`(fun n ↦ (nth Nat.Prime n : ℝ)) =Θ[atTop] (fun n ↦ (n : ℝ) * log n)`. The book indexes
primes by the positive integers while `Nat.nth` indexes them from zero; the change of index
by one is immaterial to `Θ`, so the statement is faithful to the source. -/
theorem nth_prime_isTheta_nat_mul_log :
    Asymptotics.IsTheta atTop (fun n : ℕ ↦ ((nth Nat.Prime n : ℕ) : ℝ))
      (fun n : ℕ ↦ (n : ℝ) * Real.log n) :=
  sorry

/-- Projection of Exercise 5.1.1 onto its upper-order half: the `n`th prime is `O(n log n)`, i.e.
`pₙ ≤ C · n log n` for some constant `C ≥ 0` and all sufficiently large `n`. -/
theorem nth_prime_isBigO_nat_mul_log :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ ((nth Nat.Prime n : ℕ) : ℝ))
      (fun n : ℕ ↦ (n : ℝ) * Real.log n) :=
  sorry

/-- Projection of Exercise 5.1.1 onto its lower-order half: `n log n` is `O(pₙ)`, the direction
asserting that the `n`th prime is not asymptotically smaller than `n log n`. -/
theorem nth_prime_isBigO_of_nat_mul_log :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n)
      (fun n : ℕ ↦ ((nth Nat.Prime n : ℕ) : ℝ)) :=
  sorry

/-- Exercise 5.1.1 in explicit-constant form: the `n`th prime is eventually bounded by
`C · n log n` for some positive real constant `C`, the usable numeric reading of the
upper-order half of the `Θ` statement. -/
theorem nth_prime_le_const_mul_nat_mul_log :
    ∃ C : ℝ, 0 < C ∧
      Asymptotics.IsBigOWith C atTop (fun n : ℕ ↦ ((nth Nat.Prime n : ℕ) : ℝ))
        (fun n : ℕ ↦ (n : ℝ) * Real.log n) :=
  sorry

end Nat
