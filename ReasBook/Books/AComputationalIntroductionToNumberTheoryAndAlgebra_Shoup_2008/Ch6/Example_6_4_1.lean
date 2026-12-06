/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Example 6.4.1: the inclusion of a subgroup of an abelian group is a homomorphism

Shoup, Example 6.35 (carried under this item's label `Example 6.4.1`): if `H` is a subgroup of an
abelian group `G`, then the inclusion map `i : H → G` is a group homomorphism.

Translation. The source writes the abelian group `G` additively and identifies the subgroup of
Definition 6.4.1 with `H : AddSubgroup G`. The inclusion is the canonical bundled homomorphism
`H.subtype : H →+ G` of Mathlib; `subtype_apply` and `coe_subtype` show that its underlying map is
the subtype inclusion, and `subtype_injective` states that this map is injective.
-/

universe u

/-
Example 6.4.1 (Shoup, Example 6.35): for an additive group `G` and `H : AddSubgroup G`, the
inclusion `H → G` is a group homomorphism, namely `H.subtype : H →+ G`, whose underlying function
is the subtype coercion. The abelian hypothesis is only needed to match the source's setting; the
inclusion itself exists for any additive group.
-/
#check (AddSubgroup.subtype : ∀ {G : Type u} [AddCommGroup G] (H : AddSubgroup G), H →+ G)
#check (AddSubgroup.subtype_apply : ∀ {G : Type u} [AddCommGroup G] {H : AddSubgroup G} (x : H),
  AddSubgroup.subtype H x = ((↑) : H → G) x)
#check (AddSubgroup.coe_subtype : ∀ {G : Type u} [AddCommGroup G] (H : AddSubgroup G),
  ⇑(AddSubgroup.subtype H) = ((↑) : H → G))
#check (AddSubgroup.subtype_injective : ∀ {G : Type u} [AddCommGroup G] (H : AddSubgroup G),
  Function.Injective (AddSubgroup.subtype H))
