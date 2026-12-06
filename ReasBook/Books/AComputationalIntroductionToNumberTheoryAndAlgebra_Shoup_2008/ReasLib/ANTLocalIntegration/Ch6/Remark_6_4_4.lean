/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_1_20_Map
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Remark 6.4.4: `Hom(G, G')` is a subgroup of `Map(G, G')`

Shoup, Remark 6.4.4 (the surrounding passage is printed as Theorem 6.26), §6.4 *Group homomorphisms
and isomorphisms*. Let `G` and `G'` be abelian groups, and consider the group of functions
`Map(G, G')` recalled from Example 6.19, with its pointwise operation. Then

`Hom(G, G') := {σ ∈ Map(G, G') : σ is a group homomorphism}`

is a subgroup of `Map(G, G')`.

Translation: the source's carrier `Map(G, G')` is the transparent abbreviation `Ch6.Map G G'`
(definitionally `G → G'`), inheriting the pointwise `Pi.addCommGroup`. The source's subset
`Hom(G, G')` is modelled by the bundled owner `Ch6.homSubgroup G G' : AddSubgroup (Ch6.Map G G')`,
whose carrier is `{σ | ∃ f : G →+ G', ⇑f = σ}` — i.e. `σ` is the underlying function of an
additive monoid homomorphism `G →+ G'`, which is exactly "`σ` is a group homomorphism". Because the
induced bundled `G →+ G'` is injective on underlying functions, membership is equivalent to `σ`
being additive. The membership spec `homSubgroup_mem_iff` and the closure lemmas
(`homSubgroup_zero_mem`, `homSubgroup_add_mem`, `homSubgroup_neg_mem`) recover the source's
subgroup proof.
-/

public section

universe u v

namespace Ch6

/-- `Hom(G, G')`, the source's set `{σ ∈ Map(G, G') : σ is a group homomorphism}`, as a bundled
additive subgroup of the pointwise group `Map(G, G')`. Its carrier is
`{σ | ∃ f : G →+ G', ⇑f = σ}`: the underlying functions of the additive monoid homomorphisms
`G →+ G'`, which are exactly the additive — i.e. group — homomorphisms `G → G'`. Its membership is
exposed by the labeled spec `Ch6.homSubgroup_mem_iff`. -/
def homSubgroup (G : Type u) (G' : Type v) [AddCommGroup G] [AddCommGroup G'] :
    AddSubgroup (Map G G') where
  carrier := {σ | ∃ f : G →+ G', ⇑f = σ}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro σ τ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, rfl⟩
  neg_mem' := by
    rintro σ ⟨f, rfl⟩
    exact ⟨-f, rfl⟩

/-- The source's nonemptiness clause: `Hom(G, G')` contains the zero map of `Map(G, G')`, the map
sending everything to `0_{G'}`. -/
theorem homSubgroup_zero_mem {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G'] :
    (0 : Map G G') ∈ homSubgroup G G' :=
  sorry

/-- The source's closure under addition: if `σ, τ : Map(G, G')` are group homomorphisms, so is their
pointwise sum `σ + τ`. -/
theorem homSubgroup_add_mem {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    {σ τ : Map G G'} (hσ : σ ∈ homSubgroup G G') (hτ : τ ∈ homSubgroup G G') :
    σ + τ ∈ homSubgroup G G' :=
  sorry

/-- The source's closure under negation: if `σ : Map(G, G')` is a group homomorphism, so is its
pointwise negation `-σ`. -/
theorem homSubgroup_neg_mem {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    {σ : Map G G'} (hσ : σ ∈ homSubgroup G G') : -σ ∈ homSubgroup G G' :=
  sorry

/-- Remark 6.4.4: for abelian groups `G` and `G'`, the set
`Hom(G, G') := {σ ∈ Map(G, G') : σ is a group homomorphism}` is a subgroup of the pointwise group
`Map(G, G')`. Stated as: the carrier of `Ch6.homSubgroup G G'` inside `Map(G, G')` is exactly the
source's set-builder, and `Ch6.homSubgroup G G'` is the induced `AddSubgroup`. -/
theorem homSubgroup_mem_iff {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (σ : Map G G') :
    σ ∈ homSubgroup G G' ↔ (∃ f : G →+ G', ⇑f = σ) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Remark 6.4.4: the pointwise abelian group on `Ch6.Map G G'`
-- and its apply-laws, the bundled additive homomorphisms `G →+ G'` with their additive commutative
-- group structure (so that `+`/`-` of homomorphisms exist), and the subgroup membership interface.
#check @Ch6.homSubgroup
#check @Ch6.homSubgroup_zero_mem
#check @Ch6.homSubgroup_add_mem
#check @Ch6.homSubgroup_neg_mem
#check @Ch6.homSubgroup_mem_iff
#check @Pi.addCommGroup
#check @Pi.add_apply
#check @Pi.neg_apply
#check @AddMonoidHom.instAddCommGroup
#check @AddSubgroup.mem_mk
