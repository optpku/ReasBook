/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Example 7.6.1: the inclusion of a subring is a ring homomorphism

Shoup, Example 7.41: if `S` is a subring of a ring `R`, then the inclusion map `i : S → R`
is a ring homomorphism. In mathlib this map is the bundled homomorphism
`Subring.subtype S : S →+* R`. Its elementwise formula is `Subring.subtype_apply`, i.e.
`(Subring.subtype S) x = (x : R)` for `x : S`; the function-level coercion statement is
`Subring.coe_subtype`, an equality of functions, not the pointwise formula.

No new owner is introduced: the labeled entry below records the canonical reusable surface.
Chapter 7 works with not necessarily commutative rings, so no `Algebra S R` structure is
involved.
-/

public section

universe u

/- Example 7.6.1: if `S` is a subring of a ring `R`, then the inclusion map `i : S → R` is a
ring homomorphism, realized by the canonical bundled map `Subring.subtype S : S →+* R`. -/
#check (Subring.subtype : ∀ {R : Type u} [Ring R] (S : Subring R), S →+* R)

/-
The inclusion of a subring is the coercion to the ambient ring:
`Subring.subtype_apply`, and as functions `Subring.coe_subtype`.
-/
#check (Subring.subtype_apply : ∀ {R : Type u} [Ring R] {S : Subring R} (x : S),
  Subring.subtype S x = (x : R))
#check (Subring.coe_subtype : ∀ {R : Type u} [Ring R] (S : Subring R),
  (Subring.subtype S : S → R) = (fun x : S => (x : R)))

end
