/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Example 16.3.1

Let `R` be a commutative ring with unity, let `E` be a commutative `R`-algebra,
and let `I` be an ideal of `E`. The quotient `E ⧸ I` is an `R`-algebra, and the
natural class map `ρ : E → E ⧸ I`, `α ↦ [α]_I`, is a ring homomorphism and an
`R`-linear map, hence an `R`-algebra homomorphism.

This item identifies existing mathlib structure: the quotient algebra is
`Ideal.Quotient.algebra`, and the class map is `Ideal.Quotient.mkₐ R I : E →ₐ[R] E ⧸ I`.
-/

open Ideal

universe u

variable {R E : Type u} [CommRing R] [CommRing E] [Algebra R E] (I : Ideal E)

/- Example 16.3.1: the quotient `E ⧸ I` of an `R`-algebra `E` by an ideal `I` carries the
`R`-algebra structure `Quotient.algebra R`. -/
#check (Quotient.algebra R (A := E) (I := I) : Algebra R (E ⧸ I))

/- Example 16.3.1: the natural map `ρ`, sending `α` to the class `[α]_I`, is the
`R`-algebra homomorphism `Quotient.mkₐ R I : E →ₐ[R] E ⧸ I`, hence in particular a ring
homomorphism and an `R`-linear map. -/
#check (Quotient.mkₐ R I : E →ₐ[R] E ⧸ I)
#check (Quotient.mkₐ R I).toRingHom
#check (Quotient.mkₐ R I).toLinearMap

/- Example 16.3.1: the ring-homomorphism and linear-map views of `ρ` are the canonical
class map `Ideal.Quotient.mk I`, and `ρ` is compatible with the algebra structure maps. -/
#check (Quotient.mkₐ_toRingHom R I : (Quotient.mkₐ R I).toRingHom = Ideal.Quotient.mk I)
#check (Quotient.mkₐ_eq_mk R I : ⇑(Quotient.mkₐ R I) = Ideal.Quotient.mk I)
#check (Quotient.mk_comp_algebraMap R I :
  (Ideal.Quotient.mk I).comp (algebraMap R E) = algebraMap R (E ⧸ I))
