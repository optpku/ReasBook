/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Exercise 6.2.3: subgroups containing `H₁ ∪ H₂` contain `H₁ + H₂`

Canonical anchors: `AddSubgroup.mem_sup`, `AddSubgroup.add_mem_sup`, `sup_le_iff`, and
`sup_eq_right` from `Mathlib.Algebra.Group.Subgroup.Lattice` characterize and manipulate the
sum `H₁ ⊔ H₂`.

Shoup, Exercise 6.10 (carried under this item's label `Exercise 6.2.3`): let `G` be an abelian
group with subgroups `H₁` and `H₂`. Every subgroup `H ≤ G` containing `H₁ ∪ H₂` contains all of
`H₁ + H₂`, and `H₁ ⊆ H₂` if and only if `H₁ + H₂ = H₂`.

Translation. Subgroups are bundled `AddSubgroup` objects on an `AddCommGroup`, the containment
`H₁ ∪ H₂ ⊆ H` is the pair of inequalities `H₁ ≤ H` and `H₂ ≤ H`, and the subgroup sum `H₁ + H₂`
is the lattice supremum `H₁ ⊔ H₂`, whose carrier is `{a + b : a ∈ H₁, b ∈ H₂}` by
`AddSubgroup.mem_sup`.
-/

public section

namespace Ch6

variable {G : Type u}

/-- Exercise 6.2.3 (1): if `G` is an abelian group with subgroups `H₁`, `H₂` and `H` is a subgroup
with `H₁ ⊆ H` and `H₂ ⊆ H`, then `H` contains the subgroup sum `H₁ + H₂`, i.e.
`H₁ ⊔ H₂ ≤ H`. -/
theorem exercise_6_2_3 [AddCommGroup G] (H H₁ H₂ : AddSubgroup G)
    (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) : H₁ ⊔ H₂ ≤ H :=
  sorry

/-- Exercise 6.2.3 (2): for subgroups `H₁`, `H₂` of an abelian group `G`, one has
`H₁ ⊆ H₂` if and only if `H₁ + H₂ = H₂`, i.e. `H₁ ≤ H₂ ↔ H₁ ⊔ H₂ = H₂`. -/
theorem exercise_6_2_3_sup_eq [AddCommGroup G] (H₁ H₂ : AddSubgroup G) :
    H₁ ≤ H₂ ↔ H₁ ⊔ H₂ = H₂ :=
  sorry

end Ch6
