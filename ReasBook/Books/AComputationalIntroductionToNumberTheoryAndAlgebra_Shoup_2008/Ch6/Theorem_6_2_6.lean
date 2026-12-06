/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Theorem 6.2.6: the intersection of two subgroups of an abelian group

Shoup, Theorem 6.12 (carried under this item's label `Theorem 6.2.6`): if `H₁` and `H₂` are
subgroups of an abelian group `G`, then so is `H₁ ∩ H₂`.

Translation: the source's set intersection `H₁ ∩ H₂` is exactly the lattice meet
`H₁ ⊓ H₂ : AddSubgroup G`, whose subgroup structure is supplied by the canonical mathlib
`Min (AddSubgroup G)` instance rather than re-derived. This file keeps the labeled source-facing
entry as a thin check of that bundled meet, together with the canonical membership bridge reading
`a ∈ H₁ ∩ H₂` and the canonical set-level law identifying the carrier of `H₁ ⊓ H₂` with
`(H₁ : Set G) ∩ (H₂ : Set G)`. The source's abelian hypothesis is preserved even though the meet
exists for any `AddGroup`.
-/

public section

universe u

namespace Ch6

variable {G : Type u} [AddCommGroup G] {H₁ H₂ : AddSubgroup G}

/-
Theorem 6.2.6: if `H₁` and `H₂` are subgroups of an abelian group `G`, then the intersection
`H₁ ∩ H₂` is again a subgroup of `G`. The bundled lattice meet `H₁ ⊓ H₂` is an element of
`AddSubgroup G`, so it contains `0`, is closed under addition, and is closed under negation; its
membership law is `a ∈ H₁ ⊓ H₂ ↔ a ∈ H₁ ∧ a ∈ H₂`, and its underlying set is
`(H₁ : Set G) ∩ (H₂ : Set G)`.
-/
#check (H₁ ⊓ H₂ : AddSubgroup G)

#check (@AddSubgroup.mem_inf G _ H₁ H₂ :
  ∀ {x : G}, x ∈ H₁ ⊓ H₂ ↔ x ∈ H₁ ∧ x ∈ H₂)

#check (@AddSubgroup.coe_inf G _ H₁ H₂ :
  ((H₁ ⊓ H₂ : AddSubgroup G) : Set G) = (H₁ : Set G) ∩ (H₂ : Set G))

end Ch6

end
