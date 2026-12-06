/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Example 6.4.2: the natural map from `G` to `G/H` (Shoup, Example 6.36)

Shoup, Example 6.36 (carried under this item's label `Example 6.4.2`). Let `H` be a subgroup of
an abelian group `G`. The natural map `ρ : G ⟶ G ⧸ H`, `a ↦ [a]_H`, is a group homomorphism
because `ρ (a + b) = [a + b]_H = [a]_H + [b]_H = ρ a + ρ b`. It is surjective, its kernel is
`H` (the identity element of `G ⧸ H`), and `[a]_H = H` if and only if `a ∈ H`.

Translation. The natural map is mathlib's bundled additive homomorphism `QuotientAddGroup.mk' H`;
its additivity is part of the type `G →+ G ⧸ H`, the formula `ρ a = [a]_H` is `mk'_apply`,
surjectivity is `mk'_surjective`, the kernel statement is `ker_mk'`, and the membership criterion
(with the zero class playing the role of `H`) is `eq_zero_iff`.
-/

universe u

variable (G : Type u) [AddCommGroup G] (H : AddSubgroup G)

-- Example 6.4.2: the natural map `ρ : G ⟶ G ⧸ H` is an additive group homomorphism `G →+ G ⧸ H`.
#check (QuotientAddGroup.mk' H : G →+ G ⧸ H)

-- Example 6.4.2: the defining formula `ρ a = [a]_H`.
#check (QuotientAddGroup.mk'_apply H : ∀ a : G, QuotientAddGroup.mk' H a = (a : G ⧸ H))

-- Example 6.4.2: the natural map `ρ` is surjective.
#check (QuotientAddGroup.mk'_surjective H : Function.Surjective (QuotientAddGroup.mk' H))

-- Example 6.4.2: the kernel of `ρ` is `H`.
#check (QuotientAddGroup.ker_mk' H : AddMonoidHom.ker (QuotientAddGroup.mk' H) = H)

-- Example 6.4.2: `[a]_H` is the identity element of `G ⧸ H` if and only if `a ∈ H`.
#check (QuotientAddGroup.eq_zero_iff (N := H) : ∀ a : G, (a : G ⧸ H) = 0 ↔ a ∈ H)
