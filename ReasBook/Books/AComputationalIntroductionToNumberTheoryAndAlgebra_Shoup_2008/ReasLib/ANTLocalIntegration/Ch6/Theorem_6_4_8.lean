/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Remark_6_4_4
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch6.Remark_6_4_4

/-!
# Theorem 6.4.8: `Hom(G, G')` is a subgroup of `Map(G, G')`

Shoup, Theorem 6.26 (carried under this item's label `Theorem 6.4.8`), §6.4 *Group homomorphisms and
isomorphisms*. Let `G` and `G'` be abelian groups, and consider the group of functions `Map(G, G')`
with its pointwise operation. Then

`Hom(G, G') := {σ ∈ Map(G, G') : σ is a group homomorphism}`

is a subgroup of `Map(G, G')`.

Translation: the bundled owner of `Hom(G, G')` is
`Ch6.homSubgroup G G' : AddSubgroup (Ch6.Map G G')` (see `Ch6/Remark_6_4_4.lean`), whose carrier
`{σ | ∃ f : G →+ G', ⇑f = σ}` is exactly the source's set-builder. This item records the
theorem-level statement at that owner, together with apply-level bridges identifying the
subgroup's zero, addition, and negation with the pointwise laws displayed in the source:
`(σ + τ)(a) = σ(a) + τ(a)` and `(-σ)(a) = -σ(a)` for all `a : G`.
-/

public section

universe u v

namespace Ch6

/-- Theorem 6.4.8: for abelian groups `G` and `G'`, the set
`Hom(G, G') := {σ ∈ Map(G, G') : σ is a group homomorphism}` is a subgroup of the pointwise group
`Map(G, G')`. Formally, `Ch6.homSubgroup G G'` is a bundled `AddSubgroup (Ch6.Map G G')` whose
carrier is exactly the source set-builder, so `Hom(G, G')` is the subgroup of `Map(G, G')` carried
by the additive homomorphisms `G →+ G'`. -/
theorem addHomSubgroup_t6_4_8 (G : Type u) (G' : Type v) [AddCommGroup G] [AddCommGroup G'] :
    homSubgroup G G' = {σ : Map G G' | ∃ f : G →+ G', ⇑f = σ} :=
  by rfl

/-- Companion membership form of Theorem 6.4.8: a function `σ : Map(G, G')` lies in
`Ch6.homSubgroup G G'` exactly when it is the underlying function of an additive homomorphism
`f : G →+ G'`, i.e. exactly when `σ` is a group homomorphism. -/
theorem addHomSubgroup_mem_iff {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (σ : Map G G') :
    σ ∈ homSubgroup G G' ↔ ∃ f : G →+ G', ⇑f = σ :=
  by rfl

/-- Theorem 6.4.8, zero clause: the identity element of `Hom(G, G')` is the map sending
everything in `G` to `0_{G'}`, so `(0 : Hom(G, G'))(a) = 0` for all `a : G`. -/
theorem addHomSubgroup_zero_apply {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (a : G) :
    ((0 : homSubgroup G G') : Map G G') a = (0 : G') :=
  rfl

/-- Theorem 6.4.8, addition clause: the subgroup operation on `Hom(G, G')` is pointwise, i.e.
`(σ + τ)(a) = σ(a) + τ(a)` for all `σ, τ : Hom(G, G')` and all `a : G`. -/
theorem addHomSubgroup_add_apply {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (σ τ : homSubgroup G G') (a : G) :
    ((σ + τ : homSubgroup G G') : Map G G') a =
      (σ : Map G G') a + (τ : Map G G') a :=
  rfl

/-- Theorem 6.4.8, negation clause: negation in `Hom(G, G')` is pointwise, i.e.
`(-σ)(a) = -σ(a)` for all `σ : Hom(G, G')` and all `a : G`. -/
theorem addHomSubgroup_neg_apply {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (σ : homSubgroup G G') (a : G) :
    ((-σ : homSubgroup G G') : Map G G') a = -((σ : Map G G') a) :=
  rfl

end Ch6

end
