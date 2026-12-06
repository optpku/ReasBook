/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Exponent

/-!
# Theorem 6.5.14

Source: Shoup, Theorem 6.40, §6.5 Cyclic groups.

The exponent of an abelian group `G` is mathlib's `AddMonoid.exponent G`: the non-negative
generator of the subgroup of `ℤ` killing `G`, equivalently the least non-negative `m` with
`m • g = 0` for all `g` (see `AddMonoid.exponent_min`). The source states that if `G₁` and
`G₂` are abelian groups of exponents `m₁` and `m₂`, then the exponent of `G₁ × G₂` is
`lcm m₁ m₂`. The reusable formalized owner is mathlib's `AddMonoid.exponent_prod`, whose
statement is exactly this, so the item is recorded as a labeled reuse surface rather than a
new alias owner.
-/

universe u

/-- Theorem 6.5.14 (Shoup, Theorem 6.40): if `G₁` and `G₂` are abelian groups of exponents
`m₁` and `m₂`, then the exponent of `G₁ × G₂` is `lcm m₁ m₂`. The reusable owner is mathlib's
`AddMonoid.exponent_prod`, stated here over the source's abelian-group hypotheses with
`m₁ := AddMonoid.exponent G₁` and `m₂ := AddMonoid.exponent G₂`. -/
example (G₁ G₂ : Type u) [AddCommGroup G₁] [AddCommGroup G₂] :
    AddMonoid.exponent (G₁ × G₂) = lcm (AddMonoid.exponent G₁) (AddMonoid.exponent G₂) :=
  AddMonoid.exponent_prod

/-
Theorem 6.5.14 (canonical owner): the exponent of a product is the lcm of the exponents.

The source statement over abelian groups `G₁`, `G₂` is the instance of the canonical product
formula `AddMonoid.exponent (M₁ × M₂) = lcm (AddMonoid.exponent M₁) (AddMonoid.exponent M₂)`
(available for arbitrary additive monoids) at `M₁ := G₁`, `M₂ := G₂`.
-/
#check (AddMonoid.exponent_prod :
    ∀ {M₁ M₂ : Type u} [AddMonoid M₁] [AddMonoid M₂],
      AddMonoid.exponent (M₁ × M₂) = lcm (AddMonoid.exponent M₁) (AddMonoid.exponent M₂))

-- Supplementary canonical owners referenced by the statement.
#check @AddMonoid.exponent
#check @AddMonoid.exponent_min
#check @AddMonoid.exponent_ne_zero_of_finite
