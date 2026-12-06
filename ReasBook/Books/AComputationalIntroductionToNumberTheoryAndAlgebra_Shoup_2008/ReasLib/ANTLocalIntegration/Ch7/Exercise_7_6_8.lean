/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Ring.Equiv

@[expose] public section

/-!
# Quotients of a product ring by a product of ideals

For commutative rings `R₁`, `R₂` and ideals `I₁ ≤ R₁`, `I₂ ≤ R₂`, the quotient of the product
ring `R₁ × R₂` by the product ideal `Ideal.prod I₁ I₂` is the product of the quotients
`R₁ ⧸ I₁` and `R₂ ⧸ I₂`.

* `exercise_7_6_8` is the bundled ring equivalence
  `(R₁ × R₂) ⧸ (Ideal.prod I₁ I₂) ≃+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂)`.
* `exercise_7_6_8_apply` and `exercise_7_6_8_symm_apply` compute the map and its inverse on
  quotient classes of pairs and pairs of classes.
* `exercise_7_6_8_fst` and `exercise_7_6_8_snd` compute the two coordinate projections.

`quotientProdHom` is the explicit map and `quotientProdHom_bijective` its bijectivity, which a
later proof stage discharges; `exercise_7_6_8` packages the two into the bundled `RingEquiv` with
no deferred data of its own.

The concrete map is the one induced by the two coordinate projections of `R₁ × R₂`, each followed
by reduction modulo the corresponding ideal. Only the proof obligations are deferred.
-/

namespace Ch7

open Ideal Ideal.Quotient

universe u v

/-- The ring homomorphism `(R₁ × R₂) ⧸ (Ideal.prod I₁ I₂) →+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂)`
induced by the two coordinate projections followed by quotient reduction. -/
noncomputable def quotientProdHom {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) :
    (R₁ × R₂) ⧸ (Ideal.prod I₁ I₂) →+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂) :=
  Ideal.Quotient.lift (Ideal.prod I₁ I₂)
    (RingHom.prod ((Ideal.Quotient.mk I₁).comp (RingHom.fst R₁ R₂))
      ((Ideal.Quotient.mk I₂).comp (RingHom.snd R₁ R₂)))
    (fun a ha ↦ by
      rw [Ideal.mem_prod] at ha
      change (Ideal.Quotient.mk I₁ a.1, Ideal.Quotient.mk I₂ a.2) = 0
      exact Prod.ext (eq_zero_iff_mem.mpr ha.1) (eq_zero_iff_mem.mpr ha.2))

/-- The concrete map `quotientProdHom` is bijective, so the quotient of `R₁ × R₂` by
`Ideal.prod I₁ I₂` has exactly the same elements as `R₁ ⧸ I₁ × R₂ ⧸ I₂`. -/
theorem quotientProdHom_bijective {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) : Function.Bijective (quotientProdHom I₁ I₂) :=
  sorry

/-- Exercise 7.6.8: the ring isomorphism
`(R₁ × R₂) ⧸ (I₁ × I₂) ≃+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂)`.

For commutative rings `R₁`, `R₂`, with `I₁` an ideal of `R₁` and `I₂` an ideal
of `R₂`, the ring `R₁ × R₂` modulo the product ideal `I₁ × I₂` (that is, `Ideal.prod I₁ I₂`) is
canonically isomorphic to `R₁/I₁ × R₂/I₂`, i.e.
`(R₁ × R₂) ⧸ (Ideal.prod I₁ I₂) ≃+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂)`. -/
noncomputable def exercise_7_6_8 {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) :
    (R₁ × R₂) ⧸ (Ideal.prod I₁ I₂) ≃+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂) :=
  RingEquiv.ofBijective (quotientProdHom I₁ I₂) (quotientProdHom_bijective I₁ I₂)

/-- The underlying ring homomorphism of the bundled ring equivalence `exercise_7_6_8` is
bijective. -/
theorem exercise_7_6_8_bijective {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) :
    Function.Bijective ((exercise_7_6_8 I₁ I₂ : (R₁ × R₂) ⧸ (Ideal.prod I₁ I₂) →+*
      (R₁ ⧸ I₁) × (R₂ ⧸ I₂))) :=
  sorry

/-- The ring isomorphism `exercise_7_6_8` sends the class of the pair `(r₁, r₂)` to the
pair of classes `(r₁ mod I₁, r₂ mod I₂)`. -/
theorem exercise_7_6_8_apply {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) (r₁ : R₁) (r₂ : R₂) :
    exercise_7_6_8 I₁ I₂
        (Ideal.Quotient.mk (I₁.prod I₂) (r₁, r₂)) =
      (Ideal.Quotient.mk I₁ r₁, Ideal.Quotient.mk I₂ r₂) :=
  sorry

/-- The inverse of `exercise_7_6_8` sends a pair of classes
`(r₁ mod I₁, r₂ mod I₂)` to the class of the pair `(r₁, r₂)`. -/
theorem exercise_7_6_8_symm_apply {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) (r₁ : R₁) (r₂ : R₂) :
    (exercise_7_6_8 I₁ I₂).symm
        (Ideal.Quotient.mk I₁ r₁, Ideal.Quotient.mk I₂ r₂) =
      Ideal.Quotient.mk (I₁.prod I₂) (r₁, r₂) :=
  sorry

/-- The first coordinate of `exercise_7_6_8` is the class of `r₁` in `R₁ ⧸ I₁`,
for the class of a pair `(r₁, r₂)`. -/
theorem exercise_7_6_8_fst {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) (r₁ : R₁) (r₂ : R₂) :
    (exercise_7_6_8 I₁ I₂
      (Ideal.Quotient.mk (I₁.prod I₂) (r₁, r₂))).fst =
      Ideal.Quotient.mk I₁ r₁ :=
  sorry

/-- The second coordinate of `exercise_7_6_8` is the class of `r₂` in `R₂ ⧸ I₂`,
for the class of a pair `(r₁, r₂)`. -/
theorem exercise_7_6_8_snd {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) (r₁ : R₁) (r₂ : R₂) :
    (exercise_7_6_8 I₁ I₂
      (Ideal.Quotient.mk (I₁.prod I₂) (r₁, r₂))).snd =
      Ideal.Quotient.mk I₂ r₂ :=
  sorry

end Ch7
