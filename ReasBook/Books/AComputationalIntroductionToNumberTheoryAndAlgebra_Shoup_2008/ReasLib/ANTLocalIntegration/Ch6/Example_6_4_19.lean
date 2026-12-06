/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_1_20_Map

/-!
# Example 6.4.19: the group `Map(G, G')` of functions with pointwise operation

Shoup, Example 6.4.19: for abelian groups `G` and `G'`, the set `Map(G, G')` recalled from
Example 6.19 is the group of all functions `σ : G → G'`, with the group operation defined
point-wise using the group operation of `G'`:
`(σ + τ)(a) = σ(a) + τ(a)` and `(-σ)(a) = -σ(a)` for all `σ, τ ∈ Map(G, G')` and all `a ∈ G`.

Translation: the source's carrier `Map(G, G')` is the transparent abbreviation `Ch6.Map G G'`
(definitionally `G → G'`), so it inherits mathlib's `Pi.addCommGroup` structure with no new carrier.
The two displayed pointwise laws are recovered as the labeled bridge lemmas
`example_6_4_19_map_add_apply` and `example_6_4_19_map_neg_apply`, and the inherited abelian-group
instance is recorded by a `#check` block. The subsequent Theorem 6.26 (that `Hom(G, G')` is a
subgroup of this group) is a separate item and is not folded in here.
-/

public section

universe u v

namespace Ch6

/-- Example 6.4.19 (1): for abelian groups `G` and `G'`, the pointwise addition law of the group
`Map(G, G')` displayed by the source, `(σ + τ)(a) = σ(a) + τ(a)` for all
`σ, τ ∈ Map(G, G')` and all `a ∈ G`. -/
theorem example_6_4_19_map_add_apply {G : Type u} {G' : Type v} [AddCommGroup G]
    [AddCommGroup G'] (σ τ : Map G G') (a : G) : (σ + τ) a = σ a + τ a :=
  sorry

/-- Example 6.4.19 (2): for abelian groups `G` and `G'`, the pointwise negation law of the group
`Map(G, G')` displayed by the source, `(-σ)(a) = -σ(a)` for all `σ ∈ Map(G, G')` and all
`a ∈ G`. -/
theorem example_6_4_19_map_neg_apply {G : Type u} {G' : Type v} [AddCommGroup G]
    [AddCommGroup G'] (σ : Map G G') (a : G) : (-σ) a = -(σ a) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Example 6.4.19: the inherited pointwise abelian-group
-- structure on `Ch6.Map G G'` (= `G → G'`) and its pointwise apply-laws, plus the shipped
-- source-facing bridge lemmas.
#check @Pi.addCommGroup
#check @Pi.add_apply
#check @Pi.neg_apply
#check @Ch6.Map
#check @Ch6.example_6_4_19_map_add_apply
#check @Ch6.example_6_4_19_map_neg_apply
