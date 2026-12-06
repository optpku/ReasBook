/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Index

/-!
# Theorem 6.3.3: Lagrange's theorem

Shoup, Theorem 6.15 (labelled Theorem 6.3.3 here), section 6.3: if `G` is a finite abelian group
and `H ≤ G` is a subgroup, then the order of `H` divides the order of `G`. The source proves this
from Theorem 6.3.2 (all cosets of `H` are equinumerous) together with the fact that the cosets of
`H` partition `G`.

The divisibility statement is exactly mathlib's `Subgroup.card_subgroup_dvd_card`. The
source-faithful labeled entry is stated for additive abelian groups. The book's counting argument
is recorded separately in the atomic companions `card_eq_card_mul_index`,
`index_eq_card_div_card` and `card_eq_card_mul_card_quotient`, so that downstream counting items
can use the intermediate identity rather than only the divisibility conclusion.
-/

@[expose] public section

universe u

namespace Ch6

/-- Theorem 6.3.3 (Lagrange's theorem): for a finite abelian group `G` and a subgroup `H ≤ G`,
the order of `H` divides the order of `G`. -/
theorem card_subgroup_dvd_card {G : Type u} [AddCommGroup G] [Finite G] (H : AddSubgroup G) :
    Nat.card H ∣ Nat.card G :=
  ⟨H.index, H.card_mul_index.symm⟩

/-- Theorem 6.3.3, counted form: the cosets of `H` partition `G` and each is equinumerous with
`H` (Theorem 6.3.2), so the order of `G` is the order of `H` times the index of `H` in `G`. -/
theorem card_eq_card_mul_index {G : Type u} [AddCommGroup G] [Finite G] (H : AddSubgroup G) :
    Nat.card G = Nat.card H * H.index :=
  H.card_mul_index.symm

/-- Theorem 6.3.3, counted form (spec): the index of `H` in `G` is the order of `G` divided by
the order of `H`. -/
theorem index_eq_card_div_card {G : Type u} [AddCommGroup G] [Finite G] (H : AddSubgroup G) :
    H.index = Nat.card G / Nat.card H :=
  by rw [← H.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]

/-- Theorem 6.3.3, quotient form (spec): the cardinality of `G` is the product of the
cardinality of `H` and the cardinality of the quotient `G ⧸ H`, i.e. the number of cosets. -/
theorem card_eq_card_mul_card_quotient {G : Type u} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) :
    Nat.card G = Nat.card H * Nat.card (G ⧸ H) :=
  by
    rw [← H.index_eq_card]
    exact H.card_mul_index.symm

end Ch6

end
