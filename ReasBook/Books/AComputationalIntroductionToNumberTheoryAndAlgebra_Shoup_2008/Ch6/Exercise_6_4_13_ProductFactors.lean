/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Complement
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Image factors of a product isomorphism

For abelian groups `G₁`, `G₂`, `G` and an additive equivalence `ρ : G₁ × G₂ ≃+ G`, this module
carries the two subgroups

  `imageFirstFactor ρ = ρ(G₁ × {0})`   and   `imageSecondFactor ρ = ρ({0} × G₂)`

as concrete `AddSubgroup.map` images of the product subgroups `⊤.prod ⊥` and `⊥.prod ⊤`, together
with membership specs recovering the displayed set-builder descriptions.
-/

public section

universe u v w

namespace Ch6

variable {G₁ : Type u} {G₂ : Type v} {G : Type w}
variable [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G]

/-- The first factor `H₁ = ρ(G₁ × {0_{G₂}})`, as the `AddSubgroup.map` image of the product
subgroup `G₁ × {0_{G₂}}` (`⊤.prod ⊥`) under the homomorphism underlying `ρ`. -/
def imageFirstFactor (ρ : G₁ × G₂ ≃+ G) : AddSubgroup G :=
  ((⊤ : AddSubgroup G₁).prod (⊥ : AddSubgroup G₂)).map ρ.toAddMonoidHom

/-- The second factor `H₂ = ρ({0_{G₁}} × G₂)`, as the `AddSubgroup.map` image of the product
subgroup `{0_{G₁}} × G₂` (`⊥.prod ⊤`) under the homomorphism underlying `ρ`. -/
def imageSecondFactor (ρ : G₁ × G₂ ≃+ G) : AddSubgroup G :=
  ((⊥ : AddSubgroup G₁).prod (⊤ : AddSubgroup G₂)).map ρ.toAddMonoidHom

/-- Membership spec for the first factor: `y ∈ imageFirstFactor ρ` exactly when `ρ (a₁, 0) = y`
for some `a₁ : G₁`. This recovers the source's set-builder reading `H₁ = ρ(G₁ × {0_{G₂}})`. -/
theorem mem_imageFirstFactor (ρ : G₁ × G₂ ≃+ G) (y : G) :
    y ∈ imageFirstFactor ρ ↔ ∃ a₁ : G₁, ρ (a₁, 0) = y :=
  sorry

/-- Membership spec for the second factor: `y ∈ imageSecondFactor ρ` exactly when
`ρ (0, a₂) = y` for some `a₂ : G₂`. This recovers the source's set-builder reading
`H₂ = ρ({0_{G₁}} × G₂)`. -/
theorem mem_imageSecondFactor (ρ : G₁ × G₂ ≃+ G) (y : G) :
    y ∈ imageSecondFactor ρ ↔ ∃ a₂ : G₂, ρ (0, a₂) = y :=
  sorry

end Ch6

end
