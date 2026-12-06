/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# The carrier of the join of two subgroups

For subgroups `H₁`, `H₂` of a multiplicatively written commutative group, the subgroup they
generate is the join `H₁ ⊔ H₂`, and its carrier is exactly the set of two-factor products
`a₁ * a₂` with `a₁ ∈ H₁` and `a₂ ∈ H₂`. Thus the set-builder `{a₁a₂ : a₁ ∈ H₁, a₂ ∈ H₂}` is
already a subgroup, equal to `H₁ ⊔ H₂`.
-/

public section

universe u

namespace Subgroup

variable {G : Type u} [CommGroup G]

/-- The carrier of the join `H₁ ⊔ H₂` is the set of two-factor products `a₁ * a₂` with
`a₁ ∈ H₁` and `a₂ ∈ H₂`. -/
theorem coe_sup (H₁ H₂ : Subgroup G) :
    ((H₁ ⊔ H₂ : Subgroup G) : Set G) = {x : G | ∃ a₁ ∈ H₁, ∃ a₂ ∈ H₂, a₁ * a₂ = x} :=
  sorry

end Subgroup

end
