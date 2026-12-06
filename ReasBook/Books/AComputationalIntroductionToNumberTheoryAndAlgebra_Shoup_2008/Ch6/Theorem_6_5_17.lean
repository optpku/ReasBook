/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Exponent.PrimeFactors

/-!
# Theorem 6.5.17: prime divisors of the exponent and the order of a finite abelian group

Source: Shoup, Theorem 6.43, §6.5 Cyclic groups (carried under this item's label
`Theorem 6.5.17`): if `G` is a finite abelian group, then the primes dividing the exponent of
`G` are the same as the primes dividing its order.

Translation: the exponent of `G` is mathlib's `Monoid.exponent G`; the order of `G` is the
cardinality `Nat.card G`; and "the primes dividing `n`" is the canonical finset
`n.primeFactors`, whose membership condition is `Nat.mem_primeFactors`. The source statement
becomes the equality `(Monoid.exponent G).primeFactors = (Nat.card G).primeFactors`. The two
inclusions are recorded separately as the atomic divisibility lemmas, and the per-prime reading
is recovered by the membership bridge `Monoid.mem_primeFactors_exponent_iff`.
-/

public section

universe u

/- Theorem 6.5.17: for a finite abelian group `G`, the primes dividing the exponent of `G` are
the same as the primes dividing its order; the prime-divisor finsets of `Monoid.exponent G` and
of `Nat.card G` coincide. -/
#check (Monoid.primeFactors_exponent_eq_primeFactors_card :
  ∀ {G : Type u} [CommGroup G] [Finite G],
    (Monoid.exponent G).primeFactors = (Nat.card G).primeFactors)

-- Forward direction: the exponent of `G` divides the order of `G`, so every prime dividing the
-- exponent divides the order.
#check (Monoid.dvd_card_of_dvd_exponent :
  ∀ {G : Type u} [CommGroup G] [Finite G] {p : ℕ},
    p.Prime → p ∣ Monoid.exponent G → p ∣ Nat.card G)

-- Reverse direction: a prime dividing the order of `G` is the order of an element of `G`, and
-- hence divides the exponent.
#check (Monoid.dvd_exponent_of_dvd_card :
  ∀ {G : Type u} [CommGroup G] [Finite G] {p : ℕ},
    p.Prime → p ∣ Nat.card G → p ∣ Monoid.exponent G)

-- Per-prime bridge: an element `p` is a prime divisor of the exponent of `G` exactly when it is
-- a prime divisor of the order of `G`.
#check (Monoid.mem_primeFactors_exponent_iff :
  ∀ {G : Type u} [CommGroup G] [Finite G] {p : ℕ},
    p ∈ (Monoid.exponent G).primeFactors ↔ p ∈ (Nat.card G).primeFactors)

end
