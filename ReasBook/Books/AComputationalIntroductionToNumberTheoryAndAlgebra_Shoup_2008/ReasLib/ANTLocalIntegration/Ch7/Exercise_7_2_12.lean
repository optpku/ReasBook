/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Exercise_7_2_12_RingProduct

/-!
# Exercise 7.2.12: the ring-theoretic product of subrings

Shoup, Exercise 7.13 (carried under this item's label `Exercise 7.2.12`): for subrings `S` and `T`
of a commutative ring `R` with unity, the ring-theoretic product `ST` of Exercise 7.1.2 is a
subring of `R` that contains `S ∪ T`, and it is the smallest such subring.

The product `ST` is owned by `Subring.ringTheoreticProduct` in the foundation module
`Ch7/Exercise_7_2_12_RingProduct.lean`; the declarations below state the source's clauses as
separate atomic facts about that bundled subring.
-/

open scoped Pointwise

public section

universe u

namespace Ch7

/- Exercise 7.2.12: for subrings `S` and `T` of a commutative ring `R`, the ring-theoretic
product `ST` is the bundled subring `Subring.ringTheoreticProduct S T`, whose carrier is the
subring closure of the additive subgroup product `S * T`, i.e. the finite-sum set
`{s₁ * t₁ + ⋯ + sₖ * tₖ}`; see `Subring.ringTheoreticProduct_eq_closure`. -/
#check @Subring.ringTheoreticProduct

/-- Exercise 7.2.12 (1): the ring-theoretic product `ST` of the subrings `S` and `T` contains
`S`. -/
theorem exercise_7_2_12_subset_union_left {R : Type u} [CommRing R] (S T : Subring R) {a : R}
    (ha : a ∈ S) : a ∈ Subring.ringTheoreticProduct S T :=
  sorry

/-- Exercise 7.2.12 (2): the ring-theoretic product `ST` of the subrings `S` and `T` contains
`T`. -/
theorem exercise_7_2_12_subset_union_right {R : Type u} [CommRing R] (S T : Subring R) {a : R}
    (ha : a ∈ T) : a ∈ Subring.ringTheoreticProduct S T :=
  sorry

/-- Exercise 7.2.12 (3): `ST` is the smallest subring of `R` containing `S ∪ T`; every subring
`U` with `S ≤ U` and `T ≤ U` satisfies `ST ≤ U`. -/
theorem exercise_7_2_12_le_of_union_subset {R : Type u} [CommRing R] (S T U : Subring R)
    (hS : S ≤ U) (hT : T ≤ U) : Subring.ringTheoreticProduct S T ≤ U :=
  sorry

end Ch7

#check @Subring.mem_ringTheoreticProduct
#check @Subring.ringTheoreticProduct_le_iff
#check @Ch7.exercise_7_2_12_subset_union_left
#check @Ch7.exercise_7_2_12_le_of_union_subset

end
