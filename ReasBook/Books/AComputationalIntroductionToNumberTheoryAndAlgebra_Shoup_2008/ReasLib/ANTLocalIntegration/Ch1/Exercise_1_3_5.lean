/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Ideal.Span

/-!
# Exercise 1.3.5

Let `a₁, …, aₖ ∈ ℤ` and let `d := gcd(a₁, …, aₖ)` be their normalized (nonnegative) gcd.
Then `dℤ = a₁ℤ + ⋯ + aₖℤ`; in particular there exist integers `z₁, …, zₖ` with
`d = a₁z₁ + ⋯ + aₖzₖ`.

The family is rendered as a function `a : Fin k → ℤ`, the gcd as
`(Finset.univ : Finset (Fin k)).gcd a` (the rod `Finset.gcd`, which agrees with the
`ℤ`-valued `Int.gcd`), the principal ideal `xℤ` as `Ideal.span {x}`, and the sum
`a₁ℤ + ⋯ + aₖℤ` as `∑ i : Fin k, Ideal.span {a i}`.
-/

public section

namespace Int

/-- Exercise 1.3.5 (1): for `a₁, …, aₖ ∈ ℤ` with `d = gcd(a₁, …, aₖ)`, the ideals satisfy
`dℤ = a₁ℤ + ⋯ + aₖℤ`, i.e. `Ideal.span {d} = ∑ i : Fin k, Ideal.span {a i}`. -/
theorem gcd_span_fin (k : ℕ) (a : Fin k → ℤ) :
    Ideal.span {(Finset.univ : Finset (Fin k)).gcd a} =
      ∑ i : Fin k, Ideal.span {a i} :=
  sorry

/-- Exercise 1.3.5 (2): with `d = gcd(a₁, …, aₖ)`, there exist integers `z₁, …, zₖ` such that
`d = a₁z₁ + ⋯ + aₖzₖ`, i.e. a function `z : Fin k → ℤ` with
`d = ∑ i : Fin k, a i * z i`. -/
theorem gcd_eq_sum_fin (k : ℕ) (a : Fin k → ℤ) :
    ∃ z : Fin k → ℤ,
      ((Finset.univ : Finset (Fin k)).gcd a : ℤ) = ∑ i : Fin k, a i * z i :=
  sorry

end Int
