/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Exercise 6.4.6: `G/(H₁ × H₂) ≅ G₁/H₁ × G₂/H₂` for abelian `G₁`, `G₂`

Shoup, Exercise 6.27 (labelled Exercise 6.4.6 here): if `G = G₁ × G₂` with `G₁`, `G₂` abelian,
`H₁` a subgroup of `G₁`, and `H₂` a subgroup of `G₂`, then there is a group isomorphism

  `G/(H₁ × H₂) ≅ G₁/H₁ × G₂/H₂`.

Translation: mathlib already owns this isomorphism as the canonical additive equivalence
`QuotientAddGroup.prodAddEquiv H₁ H₂ : (G₁ × G₂) ⧸ (H₁.prod H₂) ≃+ (G₁ ⧸ H₁) × (G₂ ⧸ H₂)`
(the additive image of `QuotientGroup.prodMulEquiv`). Here `H₁ × H₂` is the additive product
subgroup `H₁.prod H₂`, and additive normality of `H₁`, `H₂` is discharged automatically from the
abelian hypotheses, so no explicit normality arguments are needed. This file identifies that
canonical owner with the source statement, with no new declaration or alias.
-/

public section

universe u v

/-
Exercise 6.4.6: for abelian groups `G₁`, `G₂` and subgroups `H₁ ≤ G₁`, `H₂ ≤ G₂`, the quotient
`G/(H₁ × H₂)` — realized as `(G₁ × G₂) ⧸ (H₁.prod H₂)` — is isomorphic to `G₁/H₁ × G₂/H₂`, i.e.
to `(G₁ ⧸ H₁) × (G₂ ⧸ H₂)`. This is the canonical `QuotientAddGroup.prodAddEquiv`, whose additive
normality requirements on `H₁` and `H₂` are satisfied automatically because `G₁` and `G₂` are
abelian.
-/
#check (QuotientAddGroup.prodAddEquiv :
  {G₁ G₂ : Type} → [AddCommGroup G₁] → [AddCommGroup G₂] →
    (H₁ : AddSubgroup G₁) → (H₂ : AddSubgroup G₂) →
      [H₁.Normal] → [H₂.Normal] →
        (G₁ × G₂) ⧸ (H₁.prod H₂) ≃+ (G₁ ⧸ H₁) × (G₂ ⧸ H₂))

end
