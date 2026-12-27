/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

@[expose] public section

noncomputable section

universe u

namespace NumberField

/- Setting: for a group homomorphism `f : G₁ →* G₂` the induced ring homomorphism
`f_* : ℤ[G₁] →+* ℤ[G₂]` with `f_*(σ) = f(σ)` on basis elements is
`MonoidAlgebra.mapDomainRingHom ℤ f`, whose basis action is `MonoidAlgebra.mapDomain_single`. -/

theorem mapDomainRingHom_normElement {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [Group G₂]
    [Fintype G₂] (f : G₁ →* G₂) (U : Subgroup G₁) :
    (MonoidAlgebra.mapDomainRingHom ℤ f) (normElement U) =
      (Nat.card (U ⊓ MonoidHom.ker f : Subgroup G₁) : ℤ) • normElement (U.map f) := by
  classical
  let t : U →* U.map f := (f.comp U.subtype).codRestrict _ (fun x => ⟨x, x.2, rfl⟩)
  have ht : Function.Surjective t := fun ⟨y, x, hx, h⟩ => ⟨⟨x, hx⟩, Subtype.ext h⟩
  let e : t.ker ≃ (U ⊓ f.ker : Subgroup G₁) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have fiber (y : U.map f) : Fintype.card {x : U // t x = y} = Nat.card (U ⊓ f.ker : Subgroup G₁) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((MonoidHom.fiberEquivKerOfSurjective ht y).trans e)
  unfold normElement
  rw [map_sum, Finset.smul_sum]
  simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rw [← Fintype.sum_fiberwise t]
  apply Finset.sum_congr rfl
  intro y _
  calc
    (∑ x : {x : U // t x = y}, MonoidAlgebra.single (f x.1) (1 : ℤ)) =
        ∑ _ : {x : U // t x = y}, MonoidAlgebra.single (y : G₂) (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [show f x.1 = y from congrArg Subtype.val x.property]
    _ = _ := by simp [fiber y]

end NumberField
