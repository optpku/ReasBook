/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Algebra.Field.IsField

/-!
# Theorem 7.2.4 (source Theorem 7.6): every finite integral domain is a field

Shoup, §7.1.2 Zero divisors and integral domains (source line 10455), rendered in the source prose
as "Theorem 7.6":

> Theorem 7.6. Every finite integral domain is a field.

Here "integral domain" is the data-free predicate `IsDomain R` — a nontrivial commutative ring with
no zero divisors — and "is a field" is the predicate `IsField R`. Both are mathlib owners, and the
assertion itself is exactly mathlib's canonical `Finite.isField_of_domain`, whose hypotheses
`[CommRing R] [IsDomain R] [Finite R]` match the source verbatim. The bundled `Field R` structure,
when wanted as first-class data, is produced by the reused `Fintype.fieldOfDomain` rather than
redefined, and the elementwise conclusion of the source proof ("there is `b` with `a * b = 1`") is
the reused projection `IsField.mul_inv_cancel`.

Since the source entry identifies an existing canonical owner, the labeled entry below is a
check-only bridge: no alias, wrapper, or item-owned declaration is introduced, and no proof
obligation remains in this file.
-/

/-Theorem 7.2.4 (source Theorem 7.6). Every finite integral domain is a field: over a commutative
ring `R` that is an integral domain and finite, the field predicate `IsField R` holds. This is
mathlib's canonical `Finite.isField_of_domain`, checked here over the source hypotheses. -/
#check (Finite.isField_of_domain : (R : Type*) → [CommRing R] → [IsDomain R] → [Finite R] → IsField R)

-- Canonical mathlib owners reused by Theorem 7.2.4.
#check @Fintype.fieldOfDomain
#check @Field.toIsField
#check @IsField.toField
#check @IsField.mul_inv_cancel
