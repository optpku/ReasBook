/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Relabeling constructor for Proposition 6.4.1

A bijection between additive groups that is consistent with addition is a bundled additive
equivalence. This is the reusable primitive underlying the "renaming" description of a group
isomorphism: `{ e with map_add' := he }`.
-/

public section

universe u v

namespace Ch6

/-- A bijection `e : G ≃ G'` between abelian groups that consistently renames addition,
`e (a + b) = e a + e b`, is by definition a bundled additive equivalence `G ≃+ G'` whose
underlying equivalence is `e`. -/
def relabelingAddEquiv {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (e : G ≃ G') (he : ∀ a b : G, e (a + b) = e a + e b) : G ≃+ G' :=
  { e with map_add' := he }

/-- Specification of `relabelingAddEquiv`: the bundled additive equivalence constructed from a
renaming acts on elements as the original renaming `e`. -/
theorem relabelingAddEquiv_apply {G : Type u} {G' : Type v} [AddCommGroup G]
    [AddCommGroup G'] (e : G ≃ G') (he : ∀ a b : G, e (a + b) = e a + e b) (a : G) :
    relabelingAddEquiv e he a = e a := by
  sorry

end Ch6

end
