/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Prod

/-!
# Projection images of subgroups of a product

For additive groups `G₁`, `G₂` and a subgroup `H ≤ G₁ × G₂`, the first-coordinate projection
`prodFstImage H` collects those `a₁ : G₁` for which some `a₂ : G₂` satisfies `(a₁, a₂) ∈ H`.
It is the image of `H` under the first projection homomorphism `AddMonoidHom.fst G₁ G₂`, hence a
subgroup of `G₁`; its members are characterized by the existential condition
`∃ a₂, (a₁, a₂) ∈ H`.
-/

public section

universe u v

namespace AddSubgroup

variable {G₁ : Type u} {G₂ : Type v} [AddGroup G₁] [AddGroup G₂]

/-- The first-coordinate projection image of a subgroup `H` of `G₁ × G₂`: the subgroup of `G₁`
consisting of the first coordinates of the elements of `H`. -/
noncomputable def prodFstImage (H : AddSubgroup (G₁ × G₂)) : AddSubgroup G₁ :=
  AddSubgroup.map (AddMonoidHom.fst G₁ G₂) H

/-- A first coordinate `a₁` lies in the projection image of `H` exactly when it occurs in some
element `(a₁, a₂)` of `H`. -/
theorem prodFstImage_mem_iff (H : AddSubgroup (G₁ × G₂)) (a₁ : G₁) :
    a₁ ∈ prodFstImage H ↔ ∃ a₂ : G₂, (a₁, a₂) ∈ H :=
  AddSubgroup.mem_map.trans
    ⟨fun ⟨p, hp, hf⟩ => ⟨p.2, hf ▸ hp⟩, fun ⟨a₂, ha⟩ => ⟨(a₁, a₂), ha, rfl⟩⟩

end AddSubgroup

end
