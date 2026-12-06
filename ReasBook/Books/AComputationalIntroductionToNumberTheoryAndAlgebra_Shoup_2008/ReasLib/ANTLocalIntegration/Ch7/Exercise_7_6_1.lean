/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Exercise 7.6.1: the ring analogs of the first isomorphism theorems

Shoup, Exercise 7.45 (carried under this item's label `Exercise 7.6.1`), §7.4: "Theorems 6.23 and
6.24 also have natural ring analogs — again, one only has to show that the corresponding group
homomorphisms are also ring homomorphisms."

The two group results referred to are the first isomorphism theorem (Theorem 6.23: for a group hom
`ρ` with kernel `K`, `G/K ≃ Im ρ` via `[a]_K ↦ ρ a`) and its generalization to an arbitrary
subgroup `H ≤ Ker ρ` (Theorem 6.24: the induced map `G/H ⟶ G′` again has image `Im ρ` and is
injective if and only if `H = Ker ρ`). Their ring analogs are the first isomorphism theorem for
rings (Theorem 7.26: `R/K ≃ Im ρ`) and its generalization to an ideal `I ≤ Ker ρ` (Theorem 7.27).

Translation. The source's `R ≅ S′` becomes the bundled ring isomorphism `R ≃+* S′`
(`RingEquiv`), `Ker ρ` is `RingHom.ker ρ`, `Im ρ` is the canonical subring `ρ.range`, and the
quotient `R/I` is `Ideal.Quotient I`. The side condition `I ⊆ Ker ρ` is the explicit hypothesis
`h : I ≤ RingHom.ker ρ`, which is exactly the well-definedness datum of the induced map
`Ideal.Quotient.lift I ρ h`. Every clause below is backed by an existing canonical owner —
`RingHom.kerLift`, `RingHom.kerLift_mk`, `RingHom.quotientKerEquivRange`, `Ideal.Quotient.lift`,
`Ideal.Quotient.lift_mk`, `Ideal.injective_lift_iff`, `Ideal.ker_quotient_lift`,
and `RingHom.rangeRestrict` — so this item contributes atomic source-faithful bridge theorems only,
and the labeled `#check` block at the end names the canonical API directly. Bodies are `:= sorry`:
this is the statement stage.
-/

public section

universe u v

namespace Ch7

variable {R : Type u} {R' : Type v} [Ring R] [Ring R']

/-- Exercise 7.6.1, ring analog of Theorem 6.23 (Theorem 7.26): a ring homomorphism `ρ : R →+* R′`
induces a ring isomorphism `R ⧸ Ker ρ ≃+* Im ρ`; the bundled equivalence is the canonical
`RingHom.quotientKerEquivRange ρ`. -/
theorem exercise_7_6_1_first_isomorphism (ρ : R →+* R') :
    Nonempty (R ⧸ RingHom.ker ρ ≃+* ρ.range) := sorry

/-- Exercise 7.6.1: the explicit map underlying the first isomorphism theorem for rings sends the
coset `[a]_{Ker ρ} = Ideal.Quotient.mk (RingHom.ker ρ) a` of `a : R` to `ρ a`, here realized as
`ρ.rangeRestrict a : ρ.range`; this pins the source's `[a] ↦ ρ a`. -/
theorem exercise_7_6_1_quotientKerEquivRange_apply (ρ : R →+* R') (a : R) :
    (RingHom.quotientKerEquivRange ρ) (Ideal.Quotient.mk (RingHom.ker ρ) a) = ρ.rangeRestrict a :=
  sorry

/-- Exercise 7.6.1, ring analog of Theorem 6.24 (Theorem 7.27): for an ideal `I` contained in the
kernel `Ker ρ`, the well-definedness of the induced ring homomorphism `R ⧸ I →+* R′` is
`Ideal.Quotient.lift I ρ h` with `h : I ≤ RingHom.ker ρ`, and it sends the coset `[a]_I` of `a : R`
to `ρ a`. -/
theorem exercise_7_6_1_lift (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : I ≤ RingHom.ker ρ) (a : R) :
    (Ideal.Quotient.lift I ρ h) (Ideal.Quotient.mk I a) = ρ a := sorry

/-- Exercise 7.6.1, ring analog of Theorem 6.24 (Theorem 7.27): the induced map
`Ideal.Quotient.lift I ρ h : R ⧸ I →+* R′` has the same image as `ρ`, namely `Im ρ = ρ.range`. -/
theorem exercise_7_6_1_lift_range (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : I ≤ RingHom.ker ρ) :
    (Ideal.Quotient.lift I ρ h).range = ρ.range := sorry

/-- Exercise 7.6.1, ring analog of Theorem 6.24 (Theorem 7.27): for an ideal `I ≤ Ker ρ`, the
induced map `Ideal.Quotient.lift I ρ h : R ⧸ I →+* R′` is injective if and only if `I = Ker ρ`. -/
theorem exercise_7_6_1_lift_injective_iff (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : I ≤ RingHom.ker ρ) :
    Function.Injective (Ideal.Quotient.lift I ρ h) ↔ I = RingHom.ker ρ := sorry

-- Exercise 7.6.1: the underlying canonical owners, checked directly against mathlib.
#check @RingHom.kerLift
#check @RingHom.kerLift_mk
#check @RingHom.kerLift_injective
#check @RingHom.quotientKerEquivRange
#check @Ideal.Quotient.lift
#check @Ideal.Quotient.lift_mk
#check @Ideal.injective_lift_iff
#check @Ideal.ker_quotient_lift
#check @RingHom.range
#check @RingHom.mem_range
#check @RingHom.rangeRestrict
#check @RingHom.rangeRestrict_surjective
#check @Ch7.exercise_7_6_1_first_isomorphism
#check @Ch7.exercise_7_6_1_quotientKerEquivRange_apply
#check @Ch7.exercise_7_6_1_lift
#check @Ch7.exercise_7_6_1_lift_range
#check @Ch7.exercise_7_6_1_lift_injective_iff

end Ch7

end
