/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Defs

/-!
# Example 16.1.1

"A computational introduction to number theory and algebra", §16.1 (*Algebras*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 440.



This is a thin `Algebra`-owner bridge on mathlib's canonical `RingHom.toAlgebra`: the scalar action `c • α = τ c * α` is taken as
the definitional `SMul` field of the resulting bundled `Algebra R E`, while the module and
commutation laws are proof fields. The source's commutative ring `R` is the special case
`[CommRing R]` of the `CommSemiring R` layer required by mathlib.
-/

@[expose] public section

namespace Algebra

/-- Example 16.1.1: a ring homomorphism `τ : R →+* E` into a commutative ring `E` makes `E` an
`R`-algebra via `τ`, with multiplication `c • α = τ c * α`. The source's ring `R` is the
`[CommRing R]` specialization of this semiring-level constructor. -/
abbrev algebraVia (R : Type u) (E : Type v) [CommSemiring R] [CommRing E]
    (τ : R →+* E) : Algebra R E :=
  τ.toAlgebra

/-- The scalar multiplication of the algebra `algebraVia R E τ` is the source's
`c • α = τ c * α`. -/
theorem algebraVia_smul_def {R : Type u} {E : Type v} [CommSemiring R] [CommRing E]
    (τ : R →+* E) (c : R) (α : E) : let _ := algebraVia R E τ
    c • α = τ c * α :=
  sorry

/-- The algebra structure map of `algebraVia R E τ` is `τ` itself. -/
theorem algebraVia_algebraMap {R : Type u} {E : Type v} [CommSemiring R] [CommRing E]
    (τ : R →+* E) : (algebraVia R E τ).algebraMap = τ :=
  sorry

/-- The algebra structure map of an algebra structure `A` known to be `algebraVia R E τ` is `τ`;
this explicit-argument form lets downstream users avoid instance switching. -/
theorem algebraVia_algebraMap_eq {R : Type u} {E : Type v} [CommSemiring R] [CommRing E]
    (τ : R →+* E) (A : Algebra R E) (hA : A = algebraVia R E τ) :
    @algebraMap R E _ _ A = τ :=
  sorry

/-- The constructed algebra satisfies the source's bilinearity remark
`(c α) (d β) = (c d) (α β)` in the base ring. -/
theorem algebraVia_mul_smul {R : Type u} {E : Type v} [CommSemiring R] [CommRing E]
    (τ : R →+* E) (c d : R) (α β : E) : let _ := algebraVia R E τ
    (c • α) * (d • β) = (c * d) • (α * β) :=
  sorry

end Algebra
