/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Proposition_18_29
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

noncomputable section

universe u

namespace NumberField

def sigmaMap {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (f : G₁ →* G₂) :
    FreeAbelianGroup (Subgroup G₁) →+ FreeAbelianGroup (Subgroup G₂) :=
  FreeAbelianGroup.lift fun U ↦
    (Nat.card (U ⊓ MonoidHom.ker f : Subgroup G₁) : ℤ) • FreeAbelianGroup.of (U.map f)

theorem sigmaMap_of {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (f : G₁ →* G₂) (U : Subgroup G₁) :
    sigmaMap f (FreeAbelianGroup.of U) =
      (Nat.card (U ⊓ MonoidHom.ker f : Subgroup G₁) : ℤ) • FreeAbelianGroup.of (U.map f) := FreeAbelianGroup.lift_apply_of _ _

theorem sigmaMap_mem_normRelation {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [Group G₂]
    [Fintype G₂] (f : G₁ →* G₂) {x : FreeAbelianGroup (Subgroup G₁)}
    (hx : x ∈ normRelation G₁) : sigmaMap f x ∈ normRelation G₂ := by
  let push := (MonoidAlgebra.mapDomainRingHom ℤ f).toAddMonoidHom
  have comm : (normMap G₂).comp (sigmaMap f) = push.comp (normMap G₁) := by
    apply FreeAbelianGroup.lift_ext
    intro U
    change normMap _ (sigmaMap f (FreeAbelianGroup.of U)) =
      (MonoidAlgebra.mapDomainRingHom ℤ f) (normMap _ (FreeAbelianGroup.of U))
    rw [sigmaMap_of, map_zsmul, normMap_of, normMap_of, mapDomainRingHom_normElement]
  change normMap G₁ x = 0 at hx
  change normMap G₂ (sigmaMap f x) = 0
  have eq : normMap G₂ (sigmaMap f x) = push (normMap G₁ x) := DFunLike.congr_fun comm x
  rw [eq, hx, map_zero]

def normRelationMap {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (f : G₁ →* G₂) : normRelation G₁ →+ normRelation G₂ :=
  ((sigmaMap f).comp (normRelation G₁).subtype).codRestrict (normRelation G₂)
    fun x ↦ sigmaMap_mem_normRelation f x.2

/-- The value of the restricted homomorphism `NR(f)` on a norm relation `x ∈ NR(G₁)`: on the
underlying element of `ℤΣ(G₁)` it agrees with `sigmaMap f = f_*`. -/
theorem normRelationMap_coe {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (f : G₁ →* G₂) (x : normRelation G₁) :
    (normRelationMap f x : FreeAbelianGroup (Subgroup G₂)) =
      sigmaMap f (x : FreeAbelianGroup (Subgroup G₁)) := rfl

theorem sigmaMap_toFreeAbelianGroup {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [Group G₂]
    [Fintype G₂] (f : G₁ →* G₂) (n : Subgroup G₁ →₀ ℤ) :
    sigmaMap f (Finsupp.toFreeAbelianGroup n) =
      ∑ U ∈ n.support,
        (n U * (Nat.card (U ⊓ MonoidHom.ker f : Subgroup G₁) : ℤ)) •
          FreeAbelianGroup.of (U.map f) := by
  classical
  have hn : (∑ U ∈ n.support, Finsupp.single U (n U)) = n := Finsupp.sum_single n
  calc
    _ = sigmaMap f (Finsupp.toFreeAbelianGroup (∑ U ∈ n.support, Finsupp.single U (n U))) :=
      congrArg (fun z => sigmaMap f (Finsupp.toFreeAbelianGroup z)) hn.symm
    _ = _ := by simp only [map_sum, Finsupp.toFreeAbelianGroup_single, map_zsmul, sigmaMap_of, smul_smul]

open Classical in

theorem sigmaMap_apply_coeff {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (f : G₁ →* G₂) (n : Subgroup G₁ →₀ ℤ) (U' : Subgroup G₂) :
    FreeAbelianGroup.coeff U' (sigmaMap f (Finsupp.toFreeAbelianGroup n)) =
      ∑ U ∈ n.support.filter (fun U ↦ U.map f = U'),
        n U * (Nat.card (U ⊓ MonoidHom.ker f : Subgroup G₁) : ℤ) := by
  classical
  rw [sigmaMap_toFreeAbelianGroup, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro U _
  by_cases h : U.map f = U'
  · simp [map_zsmul, FreeAbelianGroup.coeff, h]
  · simp [map_zsmul, FreeAbelianGroup.coeff, h, Ne.symm h]

theorem normMap_sigmaMap {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (f : G₁ →* G₂) (U : Subgroup G₁) :
    normMap G₂ (sigmaMap f (FreeAbelianGroup.of U)) =
      (Nat.card (U ⊓ MonoidHom.ker f : Subgroup G₁) : ℤ) • normElement (U.map f) := by rw [sigmaMap_of, map_zsmul, normMap_of]

end NumberField
