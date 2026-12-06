/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.RingTheory.ZeroMap

/-!
# Example 7.6.9: the zero map is not a unital ring homomorphism

Source Example 7.49: for a nontrivial ring `R`, the map `ρ : R → R` sending every element to
`0_R` satisfies parts (i) and (ii) of the ring-homomorphism definition `Ch7/Definition_7_6_1`
(preservation of addition and of multiplication), but not part (iii) (preservation of `1`).

The canonical mathlib owner of parts (i) and (ii) is `NonUnitalRingHom R R`, notation
`R →ₙ+* R`, whose zero element maps every element to `0` and preserves zero, addition, and
multiplication (`NonUnitalRingHom.zero_apply`, `map_zero`, `map_add`, `map_mul`). Unitality is
owned by `RingHom R R` with `RingHom.map_one`. The reusable statements live in
`ReasLib.RingTheory.ZeroMap`: `ReasLib.exists_ringHom_of_eq_zero_iff` says that a unital ring
endomorphism sending every element to `0` exists exactly when `0 = 1` in `R`, and
`ReasLib.zeroMap_not_map_one` says that over a nontrivial ring such a map never preserves `1`.
`Ch7/Definition_7_6_1` is a labeled `#check` surface, not a declaration.
-/

universe u

/-
Example 7.6.9 (1): for a ring `R`, the zero self-map `ρ x = 0_R` satisfies parts (i) and (ii) of
the ring-homomorphism definition, and a unital ring endomorphism sending everything to `0`
exists exactly when `0 = 1` in `R`.
-/
#check (ReasLib.exists_ringHom_of_eq_zero_iff :
  ∀ (R : Type u) [Ring R], (∃ f : R →+* R, ∀ x : R, f x = 0) ↔ (0 : R) = 1)

/-
Example 7.6.9 (2): for a nontrivial ring `R`, the zero map `ρ x = 0_R` fails part (iii) of the
ring-homomorphism definition, so its underlying unital map never sends `1` to `1`.
-/
#check (ReasLib.zeroMap_not_map_one :
  ∀ (R : Type u) [Ring R] [Nontrivial R] (f : R →+* R), (∀ x : R, f x = 0) → f 1 ≠ 1)

@[expose] public section

namespace Ch7

def example_7_6_9_zeroFunction (R : Type u) [Zero R] : R → R := fun _ ↦ 0

theorem example_7_6_9_zero_preserves_add_mul_but_not_one (R : Type u) [Ring R] [Nontrivial R] :
    (∀ a b : R, example_7_6_9_zeroFunction R (a + b) =
        example_7_6_9_zeroFunction R a + example_7_6_9_zeroFunction R b) ∧
    (∀ a b : R, example_7_6_9_zeroFunction R (a * b) =
        example_7_6_9_zeroFunction R a * example_7_6_9_zeroFunction R b) ∧
    example_7_6_9_zeroFunction R 1 ≠ 1 := by
  sorry

end Ch7
