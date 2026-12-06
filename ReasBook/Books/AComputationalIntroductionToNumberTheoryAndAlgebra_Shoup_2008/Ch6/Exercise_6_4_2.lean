/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Exercise 6.4.2: the componentwise map induced by a family of group homomorphisms

Shoup, Exercise 6.23 (carried under this item's label `Exercise 6.4.2`): let `ρᵢ : Gᵢ → Gᵢ′`, for
`i = 1, …, k`, be group homomorphisms. Then the componentwise map

`ρ : G₁ × ⋯ × G_k → G₁′ × ⋯ × G_k′`, `(a₁, …, a_k) ↦ (ρ₁(a₁), …, ρ_k(a_k))`

is a group homomorphism; and if every `ρᵢ` is an isomorphism, then so is `ρ`.

Translation. The tuple `G₁ × ⋯ × G_k` of abelian groups is the dependent product
`∀ i : Fin k, G i`, and a family of homomorphisms `ρᵢ : Gᵢ →+ Gᵢ′` is a dependent family
`ρ : ∀ i : Fin k, G i →+ G' i`. The componentwise map is then the canonical bundled additive
homomorphism `AddMonoidHom.piMap ρ : (∀ i, G i) →+ (∀ i, G' i)`, whose displayed value is recovered
by `AddMonoidHom.piMap_apply`; the isomorphism clause is the canonical bundled additive
equivalence `AddEquiv.piCongrRight ρ`, whose displayed value is recovered by
`AddEquiv.piCongrRight_apply`.
-/

public section

universe u v

/- Exercise 6.4.2 (1): for abelian groups `Gᵢ, Gᵢ′` and homomorphisms `ρᵢ : Gᵢ →+ Gᵢ′` indexed by
`i : Fin k`, the componentwise map `(a₁, …, a_k) ↦ (ρ₁(a₁), …, ρ_k(a_k))` is a group homomorphism.
It is the canonical bundled additive homomorphism `AddMonoidHom.piMap ρ`. -/
#check ((fun {k : ℕ} {G : Fin k → Type u} {G' : Fin k → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, AddCommGroup (G' i)] (ρ : ∀ i : Fin k, G i →+ G' i) ↦ AddMonoidHom.piMap ρ) :
  ∀ {k : ℕ} {G : Fin k → Type u} {G' : Fin k → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, AddCommGroup (G' i)], (∀ i : Fin k, G i →+ G' i) → ((∀ i, G i) →+ (∀ i, G' i)))

/- The value law of the componentwise homomorphism: `AddMonoidHom.piMap ρ` sends a tuple `a` to
`(ρᵢ(aᵢ))ᵢ`. -/
#check ((fun {k : ℕ} {G : Fin k → Type u} {G' : Fin k → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, AddCommGroup (G' i)] (ρ : ∀ i : Fin k, G i →+ G' i)
    (a : ∀ i, G i) (i : Fin k) ↦ AddMonoidHom.piMap_apply ρ a i) :
  ∀ {k : ℕ} {G : Fin k → Type u} {G' : Fin k → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, AddCommGroup (G' i)] (ρ : ∀ i : Fin k, G i →+ G' i) (a : ∀ i, G i) (i : Fin k),
    AddMonoidHom.piMap ρ a i = ρ i (a i))

/- Exercise 6.4.2 (2): if each `ρᵢ : Gᵢ ≃+ Gᵢ′` is an isomorphism, then the componentwise map
`ρ` is an isomorphism. It is the canonical bundled additive equivalence
`AddEquiv.piCongrRight ρ : (∀ i, G i) ≃+ (∀ i, G' i)`. -/
#check ((fun {k : ℕ} {G : Fin k → Type u} {G' : Fin k → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, AddCommGroup (G' i)] (ρ : ∀ i : Fin k, G i ≃+ G' i) ↦ AddEquiv.piCongrRight ρ) :
  ∀ {k : ℕ} {G : Fin k → Type u} {G' : Fin k → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, AddCommGroup (G' i)], (∀ i : Fin k, G i ≃+ G' i) → ((∀ i, G i) ≃+ (∀ i, G' i)))

/- The value law of the componentwise equivalence: `AddEquiv.piCongrRight ρ` sends a tuple `a` to
`(ρᵢ(aᵢ))ᵢ`. -/
#check ((fun {k : ℕ} {G : Fin k → Type u} {G' : Fin k → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, AddCommGroup (G' i)] (ρ : ∀ i : Fin k, G i ≃+ G' i)
    (a : ∀ i, G i) (i : Fin k) ↦ AddEquiv.piCongrRight_apply ρ a i) :
  ∀ {k : ℕ} {G : Fin k → Type u} {G' : Fin k → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, AddCommGroup (G' i)] (ρ : ∀ i : Fin k, G i ≃+ G' i) (a : ∀ i, G i) (i : Fin k),
    AddEquiv.piCongrRight ρ a i = ρ i (a i))

end
