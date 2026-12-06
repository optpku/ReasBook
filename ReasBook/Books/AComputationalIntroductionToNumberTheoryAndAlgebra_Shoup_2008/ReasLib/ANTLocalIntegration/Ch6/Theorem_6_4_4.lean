/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Equiv.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_4_3_Isomorphism

/-!
# Theorem 6.4.4: the inverse of a group isomorphism is a group isomorphism

Shoup, Theorem 6.22 (carried under this item's label `Theorem 6.4.4`): if `ρ` is a group
isomorphism of `G` with `G'`, then the inverse function `ρ⁻¹` is a group isomorphism of `G'`
with `G`. The displayed proof shows that `ρ⁻¹` is additive: from
`ρ (ρ⁻¹ a' + ρ⁻¹ b') = a' + b'` (additivity of `ρ` together with the round-trip laws) one
concludes `ρ⁻¹ a' + ρ⁻¹ b' = ρ⁻¹ (a' + b')`.

Translation. The source's `G ≅ G'` for abelian groups is the bundled additive-group isomorphism
`G ≃+ G'` (`AddEquiv`), and the inverse isomorphism `ρ⁻¹` is mathlib's canonical
`AddEquiv.symm ρ : G' ≃+ G`. The reverse direction ``of `G'` with `G`'' is exactly the
domain/codomain order of `G' ≃+ G`; the displayed additivity equation is
`AddEquiv.symm_map_add`, and the round-trip laws behind it are `AddEquiv.symm_apply_apply`
and `AddEquiv.apply_symm_apply`.
-/

public section

universe u v

namespace Ch6

/-- Theorem 6.4.4: if `ρ` is a group isomorphism of `G` with `G'`, then the inverse function
`ρ⁻¹` is a group isomorphism of `G'` with `G`. Formalized as the bundled inverse isomorphism
`ρ.symm : G' ≃+ G`, the source's `ρ⁻¹` with reversed domain and codomain. -/
abbrev theorem_6_4_4_inverse {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (ρ : G ≃+ G') : G' ≃+ G :=
  AddEquiv.symm ρ

/-- Theorem 6.4.4 (definition): the inverse isomorphism `theorem_6_4_4_inverse ρ` is the canonical
bundled inverse `AddEquiv.symm ρ`; in particular its underlying function is `ρ.symm`. -/
theorem theorem_6_4_4_inverse_def {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (ρ : G ≃+ G') : theorem_6_4_4_inverse ρ = AddEquiv.symm ρ := by
  rfl

/-- Theorem 6.4.4 (1): the bundled inverse isomorphism `theorem_6_4_4_inverse ρ` has underlying
function `ρ.symm`, i.e. it is extensionally the source's inverse function `ρ⁻¹`. -/
theorem theorem_6_4_4_inverse_spec_apply {G : Type u} {G' : Type v} [AddCommGroup G]
    [AddCommGroup G'] (ρ : G ≃+ G') :
    ⇑(theorem_6_4_4_inverse ρ) = ⇑ρ.symm := by
  rfl

/-- Theorem 6.4.4 (2): the bundled inverse isomorphism `theorem_6_4_4_inverse ρ` is additive,
i.e. the source's `ρ⁻¹ (a' + b') = ρ⁻¹ a' + ρ⁻¹ b'` for all `a' b' : G'`. -/
theorem theorem_6_4_4_inverse_spec_map_add {G : Type u} {G' : Type v} [AddCommGroup G]
    [AddCommGroup G'] (ρ : G ≃+ G') (a' b' : G') :
    theorem_6_4_4_inverse ρ (a' + b')
      = theorem_6_4_4_inverse ρ a' + theorem_6_4_4_inverse ρ b' := by
  exact map_add _ _ _

/-- Theorem 6.4.4 (apply): the bundled inverse isomorphism acts as the source's inverse function,
i.e. on `a' : G'` the value of `ρ.symm` is determined by the round-trip law
`ρ (ρ.symm a') = a'`. -/
theorem theorem_6_4_4_inverse_apply {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (ρ : G ≃+ G') (a' : G') : ρ (ρ.symm a') = a' := by
  exact ρ.apply_symm_apply a'

/-- Theorem 6.4.4 (additivity): the displayed computation of the source's proof — the inverse
function `ρ⁻¹` is additive, i.e. `ρ⁻¹ (a' + b') = ρ⁻¹ a' + ρ⁻¹ b'` for all `a' b' : G'`. This
is the additive law of the bundled inverse isomorphism. -/
theorem theorem_6_4_4_inverse_map_add {G : Type u} {G' : Type v} [AddCommGroup G]
    [AddCommGroup G'] (ρ : G ≃+ G') (a' b' : G') :
    ρ.symm (a' + b') = ρ.symm a' + ρ.symm b' := by
  exact map_add ρ.symm a' b'

/-- Theorem 6.4.4 (isomorphy reversal): consequence of the inverse isomorphism — if `G` is
isomorphic to `G'` then `G'` is isomorphic to `G`, so the source's relation `G ≅ G'` is symmetric
(its witness is the inverse isomorphism `theorem_6_4_4_inverse ρ`). -/
theorem theorem_6_4_4_inverse_is_isomorphic {G : Type u} {G' : Type v} [AddCommGroup G]
    [AddCommGroup G'] : IsIsomorphic G G' → IsIsomorphic G' G := by
  rw [isIsomorphic_def, isIsomorphic_def]
  exact fun ⟨e⟩ ↦ ⟨e.symm⟩

end Ch6

end

-- Canonical mathlib owners reused by Theorem 6.4.4: the bundled inverse of an additive-group
-- isomorphism, its additivity law, and its round-trip laws.
#check @AddEquiv.symm
#check @AddEquiv.symm_map_add
#check @AddEquiv.symm_apply_apply
#check @AddEquiv.apply_symm_apply
#check @Ch6.theorem_6_4_4_inverse
#check @Ch6.theorem_6_4_4_inverse_def
#check @Ch6.theorem_6_4_4_inverse_spec_apply
#check @Ch6.theorem_6_4_4_inverse_spec_map_add
#check @Ch6.theorem_6_4_4_inverse_apply
#check @Ch6.theorem_6_4_4_inverse_map_add
#check @Ch6.theorem_6_4_4_inverse_is_isomorphic
