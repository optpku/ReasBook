/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Exercise 6.4.9: `G/(H + K) ≅ ρ(G)/ρ(H)`

Shoup, Exercise 6.30 (carried under this item's label `Exercise 6.4.9`): let `ρ : G →+ G'` be a
homomorphism of abelian groups with kernel `K`, and let `H ≤ G` be a subgroup. Then we have a group
isomorphism `G/(H + K) ≅ ρ(G)/ρ(H)`, induced by the map sending the class of `g` to the class of
`ρ g`.

Translation. Subgroups are bundled `AddSubgroup` objects and `ρ` is a bundled additive-group
homomorphism. The source's subgroup sum `H + K` is the lattice supremum `H ⊔ ρ.ker`, because `K` is
the kernel of `ρ` and in an abelian group `+` on subgroups is the supremum; the image `ρ(H)` is
`H.map ρ` and `ρ(G)` is `ρ.range`, so the source quotient `ρ(G)/ρ(H)` is
`ρ.range ⧸ (H.map ρ).comap ρ.range.subtype`.

The concrete induced map `G ⧸ (H ⊔ ρ.ker) →+ ρ.range ⧸ (H.map ρ).comap ρ.range.subtype` is
`quotientSupKerHom`, realized through `QuotientAddGroup.map`, and `_apply_mk` computes it on
representatives. It is surjective (`quotientSupKerHom_surjective`) and its kernel is trivial
(`quotientSupKerHom_ker`), so the canonical first-isomorphism owner
`QuotientAddGroup.quotientKerEquivRange` yields the bundled equivalence
`quotientSupKerAddEquiv`. The source item is the coefficient-free statement
`exercise_6_4_9`, with the textbook "we have an isomorphism" form in
`quotientSupKerAddEquiv_nonempty`.
-/

public section

universe u v

namespace Ch6

variable {G : Type u} [AddCommGroup G]

/-- Exercise 6.4.9 (induced homomorphism): for a homomorphism `ρ : G →+ G'` of abelian groups and
a subgroup `H ≤ G`, the map `G/(H + ρ.ker) → ρ(G)/ρ(H)` sending the class of `g` to the class of
`ρ g`. It is the quotient map `QuotientAddGroup.map` induced by the range restriction of `ρ`, along
the inclusion `H ⊔ ρ.ker ≤ ((H.map ρ).comap ρ.range.subtype).comap ρ.rangeRestrict`, which holds
because `ker ρ ≤ ρ⁻¹(ρ(H))`. -/
noncomputable def quotientSupKerHom {G' : Type v} [AddCommGroup G'] (ρ : G →+ G')
    (H : AddSubgroup G) :
    G ⧸ (H ⊔ ρ.ker) →+ ρ.range ⧸ (H.map ρ).comap ρ.range.subtype :=
  QuotientAddGroup.map (H ⊔ ρ.ker) ((H.map ρ).comap ρ.range.subtype) ρ.rangeRestrict
    (by
      intro x hx
      rw [AddSubgroup.mem_comap]
      rw [AddSubgroup.mem_sup] at hx
      obtain ⟨a, ha, k, hk, rfl⟩ := hx
      have hk' : ρ.rangeRestrict k = 0 := by
        ext
        exact AddMonoidHom.mem_ker.mp hk
      rw [map_add, hk', add_zero]
      exact AddSubgroup.mem_comap.mpr (AddSubgroup.mem_map_of_mem ρ ha))

/-- Exercise 6.4.9 (value on representatives): the induced homomorphism `quotientSupKerHom` sends
the class of `g` in `G/(H + ρ.ker)` to the class of `ρ g` in `ρ(G)/ρ(H)`. -/
theorem quotientSupKerHom_apply_mk {G' : Type v} [AddCommGroup G'] (ρ : G →+ G')
    (H : AddSubgroup G) (g : G) :
    quotientSupKerHom ρ H (QuotientAddGroup.mk g) =
      QuotientAddGroup.mk (ρ.rangeRestrict g) :=
  sorry

/-- Exercise 6.4.9 (surjectivity): the induced homomorphism `G/(H + ρ.ker) → ρ(G)/ρ(H)` is
surjective, since every class in `ρ(G)/ρ(H)` is the class of some `ρ g`. -/
theorem quotientSupKerHom_surjective {G' : Type v} [AddCommGroup G'] (ρ : G →+ G')
    (H : AddSubgroup G) : Function.Surjective (quotientSupKerHom ρ H) :=
  sorry

/-- Exercise 6.4.9 (trivial kernel): the kernel of the induced homomorphism
`G/(H + ρ.ker) → ρ(G)/ρ(H)` is trivial. The source denominator `H + K` already accounts for the
whole kernel `K` of `ρ`, so the class of `g` lies in the kernel exactly when `g` lies in `H + K`. -/
theorem quotientSupKerHom_ker {G' : Type v} [AddCommGroup G'] (ρ : G →+ G')
    (H : AddSubgroup G) : (quotientSupKerHom ρ H).ker = ⊥ :=
  sorry

/-- Exercise 6.4.9 (denominator identity): the inverse image of `H.map ρ` under `ρ` is the
subgroup sum `H + ρ.ker`, i.e. `(H.map ρ).comap ρ = H ⊔ ρ.ker` inside `G`. This is the subgroup
identity that makes the source denominator `H + K` match `ρ⁻¹(ρ(H))`. -/
theorem comap_map_eq_sup_ker {G' : Type v} [AddCommGroup G'] (ρ : G →+ G')
    (H : AddSubgroup G) : H ⊔ ρ.ker = (H.map ρ).comap ρ :=
  sorry

/-- Exercise 6.4.9 (bundled equivalence): the concrete quotient isomorphism
`G/(H + K) ≃+ ρ(G)/ρ(H)`, i.e. `G ⧸ (H ⊔ ρ.ker) ≃+ ρ.range ⧸ (H.map ρ).comap ρ.range.subtype`,
realized as `QuotientAddGroup.quotientKerEquivRange` applied to the induced homomorphism
`quotientSupKerHom` together with its kernel computation `quotientSupKerHom_ker` and surjectivity
`quotientSupKerHom_surjective` onto `ρ(G)/ρ(H)`. -/
noncomputable def quotientSupKerAddEquiv {G' : Type v} [AddCommGroup G']
 (ρ : G →+ G') (H : AddSubgroup G) :
    G ⧸ (H ⊔ ρ.ker) ≃+ ρ.range ⧸ (H.map ρ).comap ρ.range.subtype :=
  AddEquiv.ofBijective (quotientSupKerHom ρ H)
    ⟨(AddMonoidHom.ker_eq_bot_iff (quotientSupKerHom ρ H)).mp (quotientSupKerHom_ker ρ H),
      quotientSupKerHom_surjective ρ H⟩

/-- Exercise 6.4.9 (value on representatives): the bundled equivalence
`quotientSupKerAddEquiv` sends the class of `g` to the class of `ρ g`, matching the
source's induced map. -/
theorem quotientSupKerAddEquiv_apply_mk {G' : Type v} [AddCommGroup G']
    (ρ : G →+ G') (H : AddSubgroup G) (g : G) :
    quotientSupKerAddEquiv ρ H (QuotientAddGroup.mk g) =
      QuotientAddGroup.mk (ρ.rangeRestrict g) :=
  sorry

/-- Exercise 6.4.9 (isomorphism form): for a homomorphism `ρ : G →+ G'` of abelian groups and a
subgroup `H ≤ G`, the source quotient `G/(H + K)` is isomorphic to the quotient `ρ(G)/ρ(H)` of the
range of `ρ`, where `K = ker ρ`. This is the textbook "we have a group isomorphism" statement,
exhibited by the bundled equivalence `quotientSupKerAddEquiv`. -/
theorem quotientSupKerAddEquiv_nonempty {G' : Type v} [AddCommGroup G']
    (ρ : G →+ G') (H : AddSubgroup G) :
    Nonempty (G ⧸ (H ⊔ ρ.ker) ≃+ ρ.range ⧸ (H.map ρ).comap ρ.range.subtype) :=
  ⟨quotientSupKerAddEquiv ρ H⟩

/-- Exercise 6.4.9: let `ρ : G →+ G'` be a homomorphism of abelian groups with kernel `K` and let
`H ≤ G` be a subgroup. Then we have a group isomorphism `G/(H + K) ≅ ρ(G)/ρ(H)`, realized as the
bundled additive equivalence `G ⧸ (H ⊔ ρ.ker) ≃+ ρ.range ⧸ (H.map ρ).comap ρ.range.subtype` sending
the class of `g` to the class of `ρ g`. -/
noncomputable def exercise_6_4_9 {G' : Type v} [AddCommGroup G'] (ρ : G →+ G')
    (H : AddSubgroup G) :
    G ⧸ (H ⊔ ρ.ker) ≃+ ρ.range ⧸ (H.map ρ).comap ρ.range.subtype :=
  quotientSupKerAddEquiv ρ H

end Ch6

end
