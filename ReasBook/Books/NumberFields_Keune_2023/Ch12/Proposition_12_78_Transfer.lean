/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Definition_12_64_GaloisModule
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

noncomputable section

universe u v

open scoped BigOperators

namespace GaloisModule

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

noncomputable def norm (A : GaloisModule K L) (H : Subgroup Gal(L/K)) [Finite H] :
    A.obj ⊤ →+ A.obj ⊤ :=
  (@Finset.univ H (Fintype.ofFinite H)).sum fun σ ↦ A.autMap (σ : Gal(L/K))

@[simp]
theorem norm_apply (A : GaloisModule K L) (H : Subgroup Gal(L/K)) [Fintype H] (x : A.obj ⊤) :
    A.norm H x = ∑ σ : H, A.autMap (σ : Gal(L/K)) x := by
  classical
  unfold norm
  have he : Fintype.ofFinite H = (inferInstance : Fintype H) := Subsingleton.elim _ _
  rw [he]
  generalize (Finset.univ : Finset H) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih, AddMonoidHom.add_apply]

theorem norm_apply_fixedSubgroup (A : GaloisModule K L) (H : Subgroup Gal(L/K)) [Finite H]
    (x : A.fixedSubgroup H) : A.norm H x = Nat.card H • x := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  rw [norm_apply, Nat.card_eq_fintype_card]
  simp only [show ∀ σ : H, A.autMap (σ : Gal(L/K)) x = x.val from
    fun σ => x.property σ σ.property, Finset.sum_const, Finset.card_univ]

structure Transfer (A : GaloisModule K L) (H : Subgroup Gal(L/K)) [Finite H] where

  toAddMonoidHom : A.obj ⊤ →+ A.obj (IntermediateField.fixedField H)

  map_autMap : ∀ (σ : Gal(L/K)), σ ∈ H → ∀ x : A.obj ⊤,
    toAddMonoidHom (A.autMap σ x) = toAddMonoidHom x

  comp_inclusionMap : ∀ y : A.obj (IntermediateField.fixedField H),
    toAddMonoidHom (A.inclusionMap H y) = Nat.card H • y

  inclusionMap_comp : ∀ x : A.obj ⊤,
    A.inclusionMap H (toAddMonoidHom x) = A.norm H x

theorem Transfer.spec {A : GaloisModule K L} {H : Subgroup Gal(L/K)} [Finite H]
    (T : A.Transfer H) :
    (∀ (σ : Gal(L/K)), σ ∈ H → ∀ x : A.obj ⊤,
        T.toAddMonoidHom (A.autMap σ x) = T.toAddMonoidHom x) ∧
      (∀ y : A.obj (IntermediateField.fixedField H),
        T.toAddMonoidHom (A.inclusionMap H y) = Nat.card H • y) ∧
      (∀ x : A.obj ⊤, A.inclusionMap H (T.toAddMonoidHom x) = A.norm H x) := ⟨T.map_autMap, T.comp_inclusionMap, T.inclusionMap_comp⟩

structure HasTransfers (A : GaloisModule K L) [Finite (Gal(L/K))] where

  transfer : ∀ H : Subgroup Gal(L/K), A.Transfer H

end GaloisModule
