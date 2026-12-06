/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_2_1_Closure
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Exercise 6.2.4: the product of two subgroups of abelian groups

Shoup, Exercise 6.11 (labelled Exercise 6.2.4 here), §6.2 *Subgroups*. Let `H₁` be a subgroup of an
abelian group `G₁` and `H₂` a subgroup of an abelian group `G₂`. The source asserts that the
product set `H₁ × H₂` is a subgroup of the product group `G₁ × G₂`.

The phrase "`H₁ × H₂` is a subgroup of `G₁ × G₂`" is recorded at the set level through the shared
§6.2 owner `Ch6.IsAddSubgroupClosure` applied to the set product `(H₁ : Set G₁) ×ˢ (H₂ : Set G₂)`.
The canonical formalized owner of the claim is mathlib's bundled constructor
`AddSubgroup.prod H₁ H₂ : AddSubgroup (G₁ × G₂)`, whose carrier is exactly that set product by
`AddSubgroup.coe_prod`; `Ch6.exercise_6_2_4_prod` pins that carrier identity.

The source-facing hypotheses keep the source's abelian wording `[AddCommGroup G₁]`,
`[AddCommGroup G₂]`, while the underlying mathlib owner needs only `[AddGroup]` on each factor.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.2.4: if `H₁` is a subgroup of an abelian group `G₁` and `H₂` is a subgroup of an
abelian group `G₂`, then the product set `H₁ × H₂` is a subgroup of the product group `G₁ × G₂`.
The product set is `(H₁ : Set G₁) ×ˢ (H₂ : Set G₂)`, and subgroup-hood is the §6.2 owner
`Ch6.IsAddSubgroupClosure` together with `Ch6.addSubgroupOfClosure`. The canonical bundled witness
is `AddSubgroup.prod H₁ H₂`, whose carrier is that set product by `Ch6.exercise_6_2_4_prod`. -/
theorem exercise_6_2_4 {G₁ : Type u} {G₂ : Type u} [AddCommGroup G₁] [AddCommGroup G₂]
    (H₁ : AddSubgroup G₁) (H₂ : AddSubgroup G₂) :
    IsAddSubgroupClosure ((H₁ : Set G₁) ×ˢ (H₂ : Set G₂)) :=
  sorry

/-- Carrier bridge for Exercise 6.2.4: the bundled product subgroup `H₁.prod H₂` provided by
mathlib has carrier exactly the source product set `(H₁ : Set G₁) ×ˢ (H₂ : Set G₂)`. This supplies
the concrete witness object underlying the source-facing claim `Ch6.exercise_6_2_4`. -/
theorem exercise_6_2_4_prod {G₁ : Type u} {G₂ : Type u} [AddCommGroup G₁] [AddCommGroup G₂]
    (H₁ : AddSubgroup G₁) (H₂ : AddSubgroup G₂) :
    ((H₁.prod H₂ : Set (G₁ × G₂)) = (H₁ : Set G₁) ×ˢ (H₂ : Set G₂)) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Exercise 6.2.4: the bundled product subgroup constructor and
-- its membership/carrier/equivalence API, together with the §6.2 set-level owner and the labeled
-- entries of this item.
#check @AddSubgroup.prod
#check @AddSubgroup.mem_prod
#check @AddSubgroup.coe_prod
#check @AddSubgroup.prodEquiv
#check @Ch6.IsAddSubgroupClosure
#check @Ch6.addSubgroupOfClosure
#check @Ch6.exercise_6_2_4
#check @Ch6.exercise_6_2_4_prod
