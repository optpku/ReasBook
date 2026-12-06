/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Subgroup.Product

/-!
# Notation 6.2.3: multiplicative notation for the product of two subgroups

Shoup, §6.2. If the abelian group `G` of Theorem 6.2.5 is written multiplicatively, the subgroup
`H₁ + H₂` defined there is written
`H₁H₂ := {a₁a₂ : a₁ ∈ H₁, a₂ ∈ H₂}`.

In a commutatively written abelian group this displayed set is already closed under multiplication,
so the subgroup `H₁H₂` is the canonical join `H₁ ⊔ H₂` in the subgroup lattice. The carrier
equation is `Subgroup.coe_sup`, and the elementwise reading of the source set-builder is the
canonical membership characterization `Subgroup.mem_sup`.
-/

public section

universe u

namespace Ch6

/-
Notation 6.2.3: for subgroups `H₁`, `H₂` of a multiplicatively written abelian group, the
product `H₁H₂ := {a₁a₂ : a₁ ∈ H₁, a₂ ∈ H₂}` is the join `H₁ ⊔ H₂`, both as a subgroup and
elementwise.
-/
#check (Subgroup.coe_sup :
  ∀ {G : Type u} [CommGroup G] (H₁ H₂ : Subgroup G),
    ((H₁ ⊔ H₂ : Subgroup G) : Set G) = {x : G | ∃ a₁ ∈ H₁, ∃ a₂ ∈ H₂, a₁ * a₂ = x})

/-
Notation 6.2.3: an element `x` lies in `H₁H₂ = H₁ ⊔ H₂` exactly when `x = a₁a₂` for some
`a₁ ∈ H₁` and `a₂ ∈ H₂`.
-/
#check (Subgroup.mem_sup :
  ∀ {G : Type u} [CommGroup G] {s t : Subgroup G} {x : G},
    x ∈ s ⊔ t ↔ ∃ a₁ ∈ s, ∃ a₂ ∈ t, a₁ * a₂ = x)

end Ch6

end
