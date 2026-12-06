/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Prod

/-!
# Theorem 6.4.3: the product of a family of group homomorphisms out of a common source

Shoup, Theorem 6.21 (carried under this item's label `Theorem 6.4.3`): let `ρᵢ : G ⟶ Gᵢ′`, for
`i = 1, …, k`, be group homomorphisms. Then the map

`ρ : G ⟶ G₁′ × ⋯ × G_k′`, `a ↦ (ρ₁(a), …, ρ_k(a))`

is a group homomorphism.

Translation. The tuple `G₁′ × ⋯ × G_k′` of abelian groups is the dependent product
`∀ i : Fin k, G' i`, and a family of homomorphisms out of the single source `G` is a dependent
family `ρ : ∀ i : Fin k, G →+ G' i`. The displayed map is then the canonical bundled additive
homomorphism `AddMonoidHom.pi ρ : G →+ (∀ i, G' i)`, whose displayed value
`a ↦ (ρ₁(a), …, ρ_k(a))` is recovered coordinatewise by the companion
`theorem_6_4_3_product_apply`.
-/

public section

universe u v

namespace Ch6

/-- Theorem 6.4.3: given abelian groups `G, Gᵢ′` and homomorphisms `ρᵢ : G →+ Gᵢ′` indexed by
`i : Fin k`, the tuple-valued map `a ↦ (ρ₁(a), …, ρ_k(a))` is a group homomorphism. Realized as
the canonical bundled additive homomorphism `AddMonoidHom.pi ρ`, i.e. the underlying functions
agree: `(fun a i ↦ ρ i a) = ⇑(AddMonoidHom.pi ρ)`. -/
theorem theorem_6_4_3_product {k : ℕ} {G : Type u} {G' : Fin k → Type v}
    [AddCommGroup G] [∀ i, AddCommGroup (G' i)] (ρ : ∀ i : Fin k, G →+ G' i) :
    (fun a i ↦ ρ i a) = ⇑(AddMonoidHom.pi ρ) :=
  rfl

/-- Auxiliary value law for Theorem 6.4.3. On an element `a : G` the map takes `a` to the tuple of
values `ρᵢ(a)`, i.e. `(AddMonoidHom.pi ρ) a i = ρ i a` for every `i : Fin k`. This is the source's
displayed formula `a ↦ (ρ₁(a), …, ρ_k(a))`, exposed without unfolding `AddMonoidHom.pi`. -/
theorem theorem_6_4_3_product_apply {k : ℕ} {G : Type u} {G' : Fin k → Type v}
    [AddCommGroup G] [∀ i, AddCommGroup (G' i)] (ρ : ∀ i : Fin k, G →+ G' i) (a : G) (i : Fin k) :
    (AddMonoidHom.pi ρ) a i = ρ i a :=
  by
    rfl

end Ch6

end

-- Canonical mathlib owners reused by Theorem 6.4.3: the family homomorphism into a dependent
-- product, together with its value law, and the binary specialization `AddMonoidHom.prod`.
#check @AddMonoidHom.pi
#check @AddMonoidHom.pi_apply
#check @AddMonoidHom.prod
#check @AddMonoidHom.prod_apply
#check @Ch6.theorem_6_4_3_product
#check @Ch6.theorem_6_4_3_product_apply
