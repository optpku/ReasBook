/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Hom

/-!
# Theorem 16.3.1

"A computational introduction to number theory and algebra", §16.3 (*R-algebra homomorphisms*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 442.





"`ρ` is an `R`-algebra homomorphism" is formalized as "there is an `AlgHom R E E′` underlying
`ρ`", i.e. `∃ f : E →ₐ[R] E′, ⇑f = ⇑ρ`. The inclusion case is the self-algebra `Algebra.id` on a
`CommRing R`, where `algebraMap R R` is the identity.
-/

public section

variable {R E F : Type*}

/-- Theorem 16.3.1 (1), canonical form: a ring homomorphism `ρ : E →+* F` underlies an
`AlgHom R E F` if and only if it commutes with `algebraMap` from `R`. -/
theorem exists_algHom_iff_commutes_algMap [CommSemiring R] [Semiring E] [Semiring F]
    [Algebra R E] [Algebra R F] (ρ : E →+* F) :
    (∃ f : E →ₐ[R] F, ⇑f = ⇑ρ) ↔ ∀ c : R, ρ (algebraMap R E c) = algebraMap R F c := sorry

/-- Theorem 16.3.1 (2), general clause in the literal source form: a ring homomorphism
`ρ : E →+* F` underlies an `AlgHom R E F` if and only if `ρ (c • 1_E) = c • 1_F` for all
`c : R`. The two sides are the image of `Algebra.algebraMap_eq_smul_one`. -/
theorem exists_algHom_iff_smul_one [CommSemiring R] [Semiring E] [Semiring F]
    [Algebra R E] [Algebra R F] (ρ : E →+* F) :
    (∃ f : E →ₐ[R] F, ⇑f = ⇑ρ) ↔ ∀ c : R, ρ (c • (1 : E)) = c • (1 : F) := sorry

/-- Theorem 16.3.1 (3), inclusion clause: for `R`-algebras via the self-algebra structure
`Algebra.id` on a commutative ring `R`, a ring endomorphism `ρ : R →+* R` is the identity ring
homomorphism if and only if it is the identity on the image of `R`, i.e. `ρ c = c` for all
`c : R`. -/
theorem ringHom_self_eq_id_iff [CommRing R] (ρ : R →+* R) :
    ρ = RingHom.id R ↔ ∀ c : R, ρ c = c := sorry

/-- Theorem 16.3.1 (4), inclusion clause in `AlgHom` form: over the self-algebra `Algebra.id`,
a ring endomorphism of `R` underlies an `R`-algebra endomorphism if and only if it is the identity
ring homomorphism. -/
theorem ringHom_self_algHom_iff [CommRing R] (ρ : R →+* R) :
    (∃ f : R →ₐ[R] R, ⇑f = ⇑ρ) ↔ ρ = RingHom.id R := sorry
