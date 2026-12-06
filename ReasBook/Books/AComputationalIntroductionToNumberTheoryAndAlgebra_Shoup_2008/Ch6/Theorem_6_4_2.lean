/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Theorem 6.4.2: composition of group homomorphisms

Shoup, Theorem 6.20 (carried under this item's label `Theorem 6.4.2`): if `ρ : G ⟶ G'` and
`ρ' : G' ⟶ G''` are group homomorphisms of abelian groups, then so is their composition
`ρ' ∘ ρ : G ⟶ G''`.

Translation. The composition is the canonical bundled additive homomorphism
`AddMonoidHom.comp ρ' ρ = ρ'.comp ρ`, whose argument order is contravariant: `ρ'.comp ρ` is the
composite `G →+ G''` sending `a ↦ ρ' (ρ a)`, i.e. `ρ' ∘ ρ` and not `ρ ∘ ρ'`. The source's displayed
computation `ρ'(ρ(a + b)) = ρ'(ρ a + ρ b) = ρ'(ρ a) + ρ'(ρ b)` is recovered through the value law
`AddMonoidHom.comp_apply`.
-/

universe u v w

/- Theorem 6.4.2: if ρ : G →+ G' and ρ' : G' →+ G'' are group homomorphisms of abelian groups, then
their composition ρ' ∘ ρ : G →+ G'' is a group homomorphism, realized as the canonical bundled
additive homomorphism `AddMonoidHom.comp ρ' ρ` (which maps a ↦ ρ' (ρ a), the contravariant argument
order of `AddMonoidHom.comp`), with the source's abelian-group hypotheses retained. -/
#check (AddMonoidHom.comp : ∀ {G : Type u} {G' : Type v} {G'' : Type w}
  [AddCommGroup G] [AddCommGroup G'] [AddCommGroup G''], (G' →+ G'') → (G →+ G') → G →+ G'')

-- Value law for the composition: on `a : G` the composite takes the value `ρ' (ρ a)`, giving the
-- source's displayed computation as the specialization at `a + b`.
#check (AddMonoidHom.comp_apply : ∀ {G : Type u} {G' : Type v} {G'' : Type w}
  [AddCommGroup G] [AddCommGroup G'] [AddCommGroup G''] (ρ' : G' →+ G'') (ρ : G →+ G') (a : G),
  (AddMonoidHom.comp ρ' ρ) a = ρ' (ρ a))
