/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.Algebra.Ring.Equiv

@[expose] public section

/-!
# Exercise 7.6.19: the Chinese remainder theorem for two comaximal ideals

For a commutative ring `R` and ideals `I J` of `R` with `I + J = ⊤`, the reduction map
`ρ : R →+* (R ⧸ I) × R ⧸ J`, `a ↦ ([a]_I, [a]_J)`, is a surjective ring homomorphism with
kernel `I * J`, and it induces a ring isomorphism `R ⧸ (I * J) ≃+* (R ⧸ I) × R ⧸ J`.

`exercise_7_6_19_reduction_lift` is the concrete reduction map with value rule
`exercise_7_6_19_reduction_lift_apply`; `exercise_7_6_19_surjective` and
`exercise_7_6_19_ker` are the two properties of the source. `exercise_7_6_19_lift` is the
descended map on `R ⧸ (I * J)`, and `exercise_7_6_19` is the bundled equivalence, which is built
from Mathlib's canonical `Ideal.quotientMulEquivQuotientProd`. The coordinate lemmas
`exercise_7_6_19_fst` and `exercise_7_6_19_snd` identify its components with the reduction maps.
-/

namespace Ch7

open Ideal Ideal.Quotient

universe u

/-- The concrete reduction map `ρ : R →+* (R ⧸ I) × R ⧸ J`, `a ↦ ([a]_I, [a]_J)`. -/
noncomputable def exercise_7_6_19_reduction_lift {R : Type u} [CommRing R] (I J : Ideal R) :
    R →+* (R ⧸ I) × R ⧸ J :=
  RingHom.prod (Ideal.Quotient.mk I : R →+* R ⧸ I) (Ideal.Quotient.mk J : R →+* R ⧸ J)

/-- The reduction map sends `a` to the pair of residue classes `([a]_I, [a]_J)`. -/
theorem exercise_7_6_19_reduction_lift_apply {R : Type u} [CommRing R] (I J : Ideal R) (a : R) :
    exercise_7_6_19_reduction_lift I J a =
      (Ideal.Quotient.mk I a, Ideal.Quotient.mk J a) :=
  sorry

/-- The reduction map `ρ : a ↦ ([a]_I, [a]_J)` is surjective when `I + J = ⊤`. -/
theorem exercise_7_6_19_surjective {R : Type u} [CommRing R] (I J : Ideal R)
    (hIJ : I + J = ⊤) : Function.Surjective (exercise_7_6_19_reduction_lift I J) :=
  sorry

/-- The reduction map `ρ : a ↦ ([a]_I, [a]_J)` has kernel `I * J`. -/
theorem exercise_7_6_19_ker {R : Type u} [CommRing R] (I J : Ideal R)
    (hIJ : I + J = ⊤) :
    RingHom.ker (exercise_7_6_19_reduction_lift I J) = I * J :=
  sorry

/-- The additive subgroup kernel of the reduction map `ρ : a ↦ ([a]_I, [a]_J)` is the ideal
`I * J`, i.e. `a` maps to `0` in both quotients precisely when `a ∈ I * J`. -/
theorem exercise_7_6_19_addKer {R : Type u} [CommRing R] (I J : Ideal R)
    (hIJ : I + J = ⊤) :
    (exercise_7_6_19_reduction_lift I J).toAddMonoidHom.ker = (I * J).toAddSubgroup :=
  sorry

/-- The kernel of the reduction map contains `I * J`; this is the side condition for descending
the reduction map along the quotient `R ⧸ (I * J)`. -/
theorem exercise_7_6_19_mul_le_ker {R : Type u} [CommRing R] (I J : Ideal R) :
    I * J ≤ RingHom.ker (exercise_7_6_19_reduction_lift I J) :=
  sorry

/-- The descended map `R ⧸ (I * J) →+* R ⧸ I × R ⧸ J` induced by the reduction map
`a ↦ ([a]_I, [a]_J)`. -/
noncomputable def exercise_7_6_19_lift {R : Type u} [CommRing R] (I J : Ideal R) :
    R ⧸ I * J →+* (R ⧸ I) × R ⧸ J :=
  Ideal.Quotient.lift (I * J) (exercise_7_6_19_reduction_lift I J)
    (exercise_7_6_19_mul_le_ker I J)

/-- The additive subgroup kernel of the descended map `R ⧸ (I * J) →+* R ⧸ I × R ⧸ J` of
Exercise 7.6.19 is trivial, since its source-side kernel is exactly `I * J`. -/
theorem exercise_7_6_19_lift_ker {R : Type u} [CommRing R] (I J : Ideal R)
    (hIJ : I + J = ⊤) :
    (exercise_7_6_19_lift I J).toAddMonoidHom.ker = ⊥ :=
  sorry

/-- The descended map sends the class of `a` modulo `I * J` to `([a]_I, [a]_J)`. -/
theorem exercise_7_6_19_lift_apply {R : Type u} [CommRing R] (I J : Ideal R) (a : R) :
    exercise_7_6_19_lift I J (Ideal.Quotient.mk (I * J) a) =
      (Ideal.Quotient.mk I a, Ideal.Quotient.mk J a) :=
  sorry

/-- **Exercise 7.6.19**. For ideals `I J` of a commutative ring `R` with `I + J = ⊤`, the ring
`R ⧸ (I * J)` is isomorphic to `R ⧸ I × R ⧸ J`. The canonical construction is used, and its
coincidence with the descended reduction map is the deferred obligation `exercise_7_6_19_eq_lift`. -/
noncomputable def exercise_7_6_19 {R : Type u} [CommRing R] (I J : Ideal R)
    (hIJ : I + J = ⊤) : R ⧸ I * J ≃+* (R ⧸ I) × R ⧸ J :=
  Ideal.quotientMulEquivQuotientProd I J (Ideal.isCoprime_iff_sup_eq.mpr (add_eq_sup I J ▸ hIJ))

/-- The first component of the isomorphism of Exercise 7.6.19 is the reduction map modulo `I`. -/
theorem exercise_7_6_19_fst {R : Type u} [CommRing R] (I J : Ideal R) (hIJ : I + J = ⊤)
    (x : R ⧸ I * J) :
    (exercise_7_6_19 I J hIJ x).1 = Ideal.Quotient.factor Ideal.mul_le_right x :=
  sorry

/-- The second component of the isomorphism of Exercise 7.6.19 is the reduction map modulo `J`. -/
theorem exercise_7_6_19_snd {R : Type u} [CommRing R] (I J : Ideal R) (hIJ : I + J = ⊤)
    (x : R ⧸ I * J) :
    (exercise_7_6_19 I J hIJ x).2 = Ideal.Quotient.factor Ideal.mul_le_left x :=
  sorry

/-- The isomorphism of Exercise 7.6.19 sends the class of `a` modulo `I * J` to the pair of
residue classes `([a]_I, [a]_J)`. -/
theorem exercise_7_6_19_apply {R : Type u} [CommRing R] (I J : Ideal R) (hIJ : I + J = ⊤)
    (a : R) :
    exercise_7_6_19 I J hIJ (Ideal.Quotient.mk (I * J) a) =
      (Ideal.Quotient.mk I a, Ideal.Quotient.mk J a) :=
  sorry

/-- The bundled equivalence `exercise_7_6_19` agrees, as a ring homomorphism, with the descended
reduction map `exercise_7_6_19_lift`; this records that the isomorphism is realized via the
reduction map, rather than merely having the same coordinate formulas. -/
theorem exercise_7_6_19_eq_lift {R : Type u} [CommRing R] (I J : Ideal R) (hIJ : I + J = ⊤) :
    (exercise_7_6_19 I J hIJ : R ⧸ I * J →+* (R ⧸ I) × R ⧸ J) =
      exercise_7_6_19_lift I J :=
  sorry

/-- The bundled equivalence of Exercise 7.6.19 is Mathlib's canonical Chinese remainder
equivalence, applied to the coprimality conclusion of `I + J = ⊤`. -/
theorem exercise_7_6_19_spec {R : Type u} [CommRing R] (I J : Ideal R) (hIJ : I + J = ⊤) :
    exercise_7_6_19 I J hIJ =
      Ideal.quotientMulEquivQuotientProd I J
        (Ideal.isCoprime_iff_sup_eq.mpr (add_eq_sup I J ▸ hIJ)) :=
  sorry

end Ch7
