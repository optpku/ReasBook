/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

/-!
# Exercise 7.6.10: quotient by `I + ker ρ` is the image modulo the image of `I`

Source (Exercise 7.55, §7.4): for a ring homomorphism `ρ : R →+* R′` with kernel `K` and an ideal
`I` of `R`, the quotient ring `R / (I + K)` is isomorphic to the image ring `ρ(R)` modulo the
ideal `ρ(I)` of that image ring.

In Lean, the source's `K` is `RingHom.ker ρ`, the ideal `I + K` is `I ⊔ RingHom.ker ρ`, and the
ideal `ρ(I)` of the image subring `ρ.range` is `I.map ρ.rangeRestrict`. The main entry
`exercise_7_6_10` is the resulting bundled `RingEquiv`, built from the third isomorphism theorem
and the first isomorphism theorem. Its computation laws are stated separately.
-/

namespace Ch7

open Ideal Ideal.Quotient

universe u

/-- The image ideal `ρ(I)` inside the image ring `ρ.range`, expressed through the surjective map
`ρ.rangeRestrict`, agrees with the image of `I ⊔ RingHom.ker ρ`. -/
theorem map_sup_ker_eq_map_sup_ker_range {R R' : Type u} [CommRing R] [CommRing R']
    (ρ : R →+* R') (I : Ideal R) :
    Ideal.map (ρ.rangeRestrict : R →+* ρ.range) I =
      Ideal.map (ρ.rangeRestrict : R →+* ρ.range) (I ⊔ RingHom.ker ρ) :=
  sorry

/-- The concrete ring homomorphism `R ⧸ (I ⊔ RingHom.ker ρ) →+* ρ.range ⧸ ρ(I)` inducing
`x mod (I ⊔ RingHom.ker ρ) ↦ ρ(x) mod ρ(I)` on quotient classes. -/
noncomputable def quotientMapToImageQuotient {R R' : Type u} [CommRing R] [CommRing R']
    (ρ : R →+* R') (I : Ideal R) :
    R ⧸ (I ⊔ RingHom.ker ρ) →+*
      (ρ.range ⧸ Ideal.map (ρ.rangeRestrict : R →+* ρ.range) I) :=
  Ideal.Quotient.lift (I ⊔ RingHom.ker ρ)
    ((Ideal.Quotient.mk (Ideal.map (ρ.rangeRestrict : R →+* ρ.range) I)).comp
      ρ.rangeRestrict) (fun x hx ↦ by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact (map_sup_ker_eq_map_sup_ker_range ρ I).ge
      (Ideal.mem_map_of_mem (ρ.rangeRestrict : R →+* ρ.range) hx))

/-- `Exercise 7.6.10`: for a ring homomorphism `ρ : R →+* R′` with kernel `RingHom.ker ρ` and an
ideal `I ≤ R`, the quotient `R / (I + RingHom.ker ρ)` is isomorphic to the image ring `ρ.range`
modulo the ideal `ρ(I)` inside that image ring. -/
noncomputable def exercise_7_6_10 {R R' : Type u} [CommRing R] [CommRing R']
    (ρ : R →+* R') (I : Ideal R) :
    R ⧸ (I ⊔ RingHom.ker ρ) ≃+*
      (ρ.range ⧸ Ideal.map (ρ.rangeRestrict : R →+* ρ.range) I) :=
  RingEquiv.ofBijective (quotientMapToImageQuotient ρ I) (sorry)

/-- The quotient map `quotientMapToImageQuotient` is bijective: it induces the first isomorphism
theorem for `ρ.rangeRestrict` on its kernel `I ⊔ RingHom.ker ρ`. -/
theorem quotientMapToImageQuotient_bijective {R R' : Type u} [CommRing R] [CommRing R']
    (ρ : R →+* R') (I : Ideal R) :
    Function.Bijective (quotientMapToImageQuotient ρ I) :=
  sorry

/-- The forward map of `exercise_7_6_10` sends the class of `x : R` to the class of `ρ x` in the
image ring. -/
theorem exercise_7_6_10_apply {R R' : Type u} [CommRing R] [CommRing R']
    (ρ : R →+* R') (I : Ideal R) (x : R) :
    exercise_7_6_10 ρ I (Ideal.Quotient.mk (I ⊔ RingHom.ker ρ) x) =
      Ideal.Quotient.mk (Ideal.map (ρ.rangeRestrict : R →+* ρ.range) I)
        (⟨ρ x, ⟨x, rfl⟩⟩ : ρ.range) :=
  sorry

/-- The inverse of `exercise_7_6_10` sends the class of `ρ x` in the image ring to the class of
`x` in `R ⧸ (I ⊔ RingHom.ker ρ)`. -/
theorem exercise_7_6_10_symm_apply {R R' : Type u} [CommRing R] [CommRing R']
    (ρ : R →+* R') (I : Ideal R) (x : R) :
    (exercise_7_6_10 ρ I).symm
        (Ideal.Quotient.mk (Ideal.map (ρ.rangeRestrict : R →+* ρ.range) I)
          (⟨ρ x, ⟨x, rfl⟩⟩ : ρ.range)) =
      Ideal.Quotient.mk (I ⊔ RingHom.ker ρ) x :=
  sorry

end Ch7
