/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Logic.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Exercise 7.6.2: ring homomorphisms from a field

The source (printed as Exercise 7.47) shows that a ring homomorphism `ρ : F →+* R` out of a field
`F` is injective, unless the codomain ring `R` is trivial, in which case every map into it
collapses. The triviality branch is stated with the library's canonical vocabulary `Subsingleton R`.

This is a thin bridge to the canonical mathlib result
`IsSimpleRing.injective_ringHom_or_subsingleton_codomain`, available for a field domain through
`DivisionRing.isSimpleRing`. All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u v

namespace Ch7

/-- **Exercise 7.6.2** (printed as Exercise 7.47). If `ρ : F →+* R` is a ring homomorphism from a
field `F` into a ring `R`, then either the codomain ring `R` is trivial (`Subsingleton R`) or `ρ`
is injective. -/
theorem exercise_7_6_2_field_hom_injective_or_subsingleton {F : Type u} {R : Type v} [Field F]
    [Ring R] (ρ : F →+* R) : Function.Injective ρ ∨ Subsingleton R := sorry

/-- Nontrivial-codomain form of Exercise 7.6.2: a ring homomorphism from a field into a nontrivial
ring is injective. -/
theorem exercise_7_6_2_injective_of_nontrivial {F : Type u} {R : Type v} [Field F] [Ring R]
    [Nontrivial R] (ρ : F →+* R) : Function.Injective ρ := sorry

/-- Exact dichotomy form of Exercise 7.6.2: for a ring homomorphism `ρ : F →+* R` out of a field,
`ρ` is injective precisely when the codomain is not trivial. The forward direction is the
contrapositive of injectivity failing on a subsingleton codomain (`ρ 0 = ρ 1` there); the reverse
direction is `exercise_7_6_2_injective_of_nontrivial`, using `¬ Subsingleton R` on a `Ring` as
`Nontrivial R`. -/
theorem exercise_7_6_2_injective_iff_not_subsingleton {F : Type u} {R : Type v} [Field F] [Ring R]
    (ρ : F →+* R) : Function.Injective ρ ↔ ¬ Subsingleton R := sorry

/-- Application of Exercise 7.6.2 to the nontrivial ring `ℤ`: every ring homomorphism from a field
to `ℤ` is injective. -/
theorem exercise_7_6_2_concrete_nontrivial_codomain {F : Type u} [Field F] (ρ : F →+* ℤ) :
    Function.Injective ρ := sorry

/- Exercise 7.6.2: the canonical mathlib owners reused by the statements above. -/
#check @IsSimpleRing.injective_ringHom_or_subsingleton_codomain
#check @DivisionRing.isSimpleRing
#check @RingHom.injective_iff_ker_eq_bot

end Ch7
