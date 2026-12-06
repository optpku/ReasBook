/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Theorem 6.5.16: elements of prime order in a finite abelian group

Source: Shoup, Theorem 6.42, §6.5 Cyclic groups (carried under this item's label
`Theorem 6.5.16`): if `G` is a finite abelian group of order `n` and `p` is a prime dividing
`n`, then `G` contains an element of order `p`.

Translation: "of order `n`" is `Nat.card G` (no separate binder `n` is kept) and "`G` contains
an element of order `p`" is the existence of `a : G` with `orderOf a = p`. This is Cauchy's
theorem, whose general (not necessarily abelian) form is mathlib's
`exists_prime_orderOf_dvd_card'`; the source's abelian and finite hypotheses are retained in the
check below.
-/

public section

universe u

variable {G : Type u} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime)
  (hdvd : p ∣ Nat.card G)

/- Theorem 6.5.16: if `G` is a finite abelian group and the prime `p` divides the order
`Nat.card G` of `G`, then there exists an element `a : G` whose order `orderOf a` is exactly
`p`. -/
#check (@exists_prime_orderOf_dvd_card' G _ _ p (Fact.mk hp) hdvd : ∃ a : G, orderOf a = p)

end
