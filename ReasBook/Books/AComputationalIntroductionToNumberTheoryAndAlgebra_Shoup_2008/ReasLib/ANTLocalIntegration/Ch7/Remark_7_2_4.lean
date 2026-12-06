/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Remark 7.2.4: a subring is a ring with the ambient identities

Shoup, §7.1.2, after Definition 7.2.3: the operations of addition and multiplication on a ring `R`
make a subring `S` of `R` into a ring, with `0_R` the additive identity of `S` and `1_R` its
multiplicative identity.

The inherited ring structure is mathlib's canonical instance `Subring.toRing S`, and the identity
compatibility is given by `Subring.coe_zero` and `Subring.coe_one`. The two identity clauses are
exposed here as atomic source-facing coercion equalities; no competing ring bundling is introduced.
-/

public section

universe u

namespace Ch7

/-- Remark 7.2.4 (1): for a subring `S` of a ring `R`, the additive identity of the ring `S`
inherited from `R` is `0_R`, i.e. `((0 : S) : R) = 0`. The `Ring S` instance is inferred from
`Subring.toRing`. -/
theorem subring_inheritedRingWithSameZero {R : Type u} [Ring R] (S : Subring R) :
    ((0 : S) : R) = (0 : R) :=
  sorry

/-- Remark 7.2.4 (2): for a subring `S` of a ring `R`, the multiplicative identity of the ring `S`
inherited from `R` is `1_R`, i.e. `((1 : S) : R) = 1`. The `Ring S` instance is inferred from
`Subring.toRing`. -/
theorem subring_inheritedRingWithSameOne {R : Type u} [Ring R] (S : Subring R) :
    ((1 : S) : R) = (1 : R) :=
  sorry

end Ch7

end
