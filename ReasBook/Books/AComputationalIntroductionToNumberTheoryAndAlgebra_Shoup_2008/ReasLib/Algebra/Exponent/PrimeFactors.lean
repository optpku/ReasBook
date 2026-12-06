/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.PrimeFin

/-!
# Prime divisors of the exponent and of the order of a finite abelian group

For a finite abelian group `G`, the primes dividing the exponent of `G` are exactly the primes
dividing the order of `G`. The exponent is mathlib's `Monoid.exponent G`, the order is the
cardinality `Nat.card G`, and "the primes dividing `n`" is the canonical finset
`n.primeFactors`, whose membership condition is `Nat.mem_primeFactors`.

The main statement is the equality of the two prime-divisor finsets. It is split into the two
divisibility directions — the exponent always divides the order, while a prime divisor of the
order is the order of some element and hence divides the exponent — together with a per-prime
membership characterization.
-/

public section

universe u

namespace Monoid

/-- For a finite abelian group `G`, the prime-divisor finsets of the exponent `Monoid.exponent G`
and of the order `Nat.card G` coincide. The per-prime reading "`p` divides the exponent iff `p`
divides the order" is recovered by `mem_primeFactors_exponent_iff`, and the two directions by
`dvd_card_of_dvd_exponent` and `dvd_exponent_of_dvd_card`. -/
theorem primeFactors_exponent_eq_primeFactors_card {G : Type u} [CommGroup G] [Finite G] :
    (Monoid.exponent G).primeFactors = (Nat.card G).primeFactors :=
  by
    ext p
    constructor
    · intro h
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
      exact hp.mem_primeFactors (hd.trans Group.exponent_dvd_nat_card) Nat.card_pos.ne'
    · intro h
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
      letI : Fact p.Prime := ⟨hp⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
      exact hp.mem_primeFactors (hg ▸ Monoid.order_dvd_exponent g) Monoid.exponent_ne_zero_of_finite

/-- For a finite abelian group `G`, every prime dividing the exponent of `G` divides the order of
`G`, because the exponent of `G` divides `Nat.card G`. -/
theorem dvd_card_of_dvd_exponent {G : Type u} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Monoid.exponent G) : p ∣ Nat.card G :=
  by
    exact hdvd.trans Group.exponent_dvd_nat_card

/-- For a finite abelian group `G`, every prime dividing the order of `G` divides the exponent of
`G`: such a prime is the order of an element of `G`, and the order of an element divides the
exponent. -/
theorem dvd_exponent_of_dvd_card {G : Type u} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card G) : p ∣ Monoid.exponent G :=
  by
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
    exact hg ▸ Monoid.order_dvd_exponent g

/-- For a finite abelian group `G` and a natural number `p`, the number `p` is a prime divisor of
the exponent of `G` exactly when it is a prime divisor of the order of `G`. -/
theorem mem_primeFactors_exponent_iff {G : Type u} [CommGroup G] [Finite G] {p : ℕ} :
    p ∈ (Monoid.exponent G).primeFactors ↔ p ∈ (Nat.card G).primeFactors :=
  by
    rw [primeFactors_exponent_eq_primeFactors_card]

end Monoid

end
