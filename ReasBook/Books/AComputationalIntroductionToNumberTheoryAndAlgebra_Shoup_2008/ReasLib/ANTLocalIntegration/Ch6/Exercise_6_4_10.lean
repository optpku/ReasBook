/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Exercise 6.4.10: subgroups above the kernel correspond to subgroups of the image

Shoup, Exercise 6.4.10 (printed as Exercise 6.31): let `ρ : G →* G'` be a surjective group
homomorphism. If `𝒮` is the set of all subgroups `H ≤ G` with `Ker ρ ≤ H`, and `𝒮'` is the set of
all subgroups of `G'`, then `𝒮` and `𝒮'` are in one-to-one correspondence via the map
`H ↦ ρ(H)`, and this correspondence preserves inclusions: for `H₁, H₂ ∈ 𝒮`,
`H₁ ≤ H₂ ↔ ρ(H₁) ≤ ρ(H₂)`.

Formal translation: the source's carrier `𝒮` is the subtype `{ H : Subgroup G // ρ.ker ≤ H }` and
`𝒮'` is `Subgroup G'`. The reusable owner is the order isomorphism `Ch6.corrOrderIso ρ hρ` sending
`H` to `H.1.map ρ` (the textbook's `ρ(H)`). Its underlying bijection is the "one-to-one
correspondence" clause and its order-reflection is the inclusion-preservation clause, both
recovered as the labeled corollaries `exercise_6_4_10 (1)` and `exercise_6_4_10 (2)` below. The
surjectivity of `ρ` is essential for surjectivity onto all of `𝒮'` and is kept explicit.
-/

@[expose] public section

universe u v

namespace Ch6

variable {G : Type u} {G' : Type v} [Group G] [Group G']

/-- Images under a group homomorphism preserve and reflect inclusion between
subgroups containing its kernel. -/
theorem corrMapRelIff (ρ : G →* G')
    (H₁ H₂ : { H : Subgroup G // ρ.ker ≤ H }) :
    H₁.1.map ρ ≤ H₂.1.map ρ ↔ H₁ ≤ H₂ := sorry

/-- For a surjective group homomorphism `ρ : G →* G'`, `corrOrderIso ρ hρ` is intended to be
the order isomorphism from the subgroups `H ≤ G` containing `Ker ρ` onto all subgroups of `G'`
whose forward map is `H ↦ ρ(H)` and whose inverse is `K ↦ ρ⁻¹(K)`. The source's sets `𝒮` and `𝒮'`
are the subtype `{ H : Subgroup G // ρ.ker ≤ H }` and `Subgroup G'` respectively, where `ρ(H)` is
`H.1.map ρ`; that this map is an order isomorphism (equivalently a bijection preserving
inclusions) whenever `ρ` is surjective is the content of the labeled clauses below. -/
def corrOrderIso (ρ : G →* G') (hρ : Function.Surjective ρ) :
    { H : Subgroup G // ρ.ker ≤ H } ≃o Subgroup G' where
  toFun H := H.1.map ρ
  invFun K := ⟨K.comap ρ, Subgroup.ker_le_comap ρ K⟩
  left_inv H := Subtype.ext (Subgroup.comap_map_eq_self H.2)
  right_inv K := Subgroup.map_comap_eq_self_of_surjective hρ K
  map_rel_iff' := fun {H₁ H₂} ↦ corrMapRelIff ρ H₁ H₂

/-- The forward map of the correspondence sends `H ∈ 𝒮` to `ρ(H) ∈ 𝒮'`, i.e.
`(corrOrderIso ρ hρ) H = H.1.map ρ`. -/
theorem corrOrderIso_apply (ρ : G →* G') (hρ : Function.Surjective ρ)
    (H : { H : Subgroup G // ρ.ker ≤ H }) :
    (corrOrderIso ρ hρ) H = H.1.map ρ :=
  sorry

/-- The inverse of the correspondence sends `K ∈ 𝒮'` back to the subgroup
`K.comap ρ ≤ G`, which contains `Ker ρ`; the inverse map is `K ↦ ρ⁻¹(K)`. -/
theorem corrOrderIso_symm_apply (ρ : G →* G') (hρ : Function.Surjective ρ)
    (K : Subgroup G') :
    ((corrOrderIso ρ hρ).symm K : Subgroup G) = K.comap ρ :=
  sorry

/-- Exercise 6.4.10 (1): the source's "one-to-one correspondence" clause: the map
`H ↦ ρ(H)` from the subgroups of `G` containing `Ker ρ` to the subgroups of `G'` is a bijection
(here `H` ranges over `𝒮 = { H : Subgroup G // ρ.ker ≤ H }` and `ρ(H)` is `H.1.map ρ`). -/
theorem corrOrderIso_bijective (ρ : G →* G') (hρ : Function.Surjective ρ) :
    Function.Bijective (fun H : { H : Subgroup G // ρ.ker ≤ H } ↦ H.1.map ρ) :=
  sorry

/-- Exercise 6.4.10 (2): the source's "inclusion-preservation" clause: for all
`H₁, H₂ ∈ 𝒮 = { H : Subgroup G // ρ.ker ≤ H }`, we have
`H₁ ≤ H₂ ↔ ρ(H₁) ≤ ρ(H₂)`, i.e. `H₁.1 ≤ H₂.1 ↔ H₁.1.map ρ ≤ H₂.1.map ρ`. -/
theorem corrOrderIso_le_iff (ρ : G →* G') (hρ : Function.Surjective ρ)
    (H₁ H₂ : { H : Subgroup G // ρ.ker ≤ H }) :
    H₁ ≤ H₂ ↔ H₁.1.map ρ ≤ H₂.1.map ρ :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Exercise 6.4.10, and the shipped source-facing bridge API.
#check @Ch6.corrOrderIso
#check @Ch6.corrOrderIso_apply
#check @Ch6.corrOrderIso_symm_apply
#check @Ch6.corrOrderIso_bijective
#check @Ch6.corrOrderIso_le_iff
#check @Subgroup.map
#check @Subgroup.comap
#check @Subgroup.comap_map_eq_self
#check @Subgroup.map_comap_eq_self_of_surjective
#check @Subgroup.map_le_map_iff
#check @Subgroup.comap_le_comap_of_surjective
