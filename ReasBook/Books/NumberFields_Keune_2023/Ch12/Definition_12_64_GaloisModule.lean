/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

structure GaloisModule (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] where

  obj : IntermediateField K L → AddCommGrpCat.{v}

  map : ∀ {E F : IntermediateField K L}, (E →ₐ[K] F) → (obj E ⟶ obj F)

  map_id : ∀ (E : IntermediateField K L), map (AlgHom.id K E) = 𝟙 (obj E)

  map_comp : ∀ {E F G : IntermediateField K L} (f : E →ₐ[K] F) (g : F →ₐ[K] G),
    map (g.comp f) = map f ≫ map g

namespace IntermediateField

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

def topAut (σ : Gal(L/K)) : (⊤ : IntermediateField K L) ≃ₐ[K] (⊤ : IntermediateField K L) :=
  ((IntermediateField.topEquiv : (⊤ : IntermediateField K L) ≃ₐ[K] L).trans σ).trans
    (IntermediateField.topEquiv : (⊤ : IntermediateField K L) ≃ₐ[K] L).symm

theorem topAut_apply (σ : Gal(L/K)) (x : (⊤ : IntermediateField K L)) :
    (topAut σ x : L) = σ x := rfl

end IntermediateField

namespace GaloisModule

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

@[simp]
theorem map_id_apply (A : GaloisModule K L) (E : IntermediateField K L) (x : A.obj E) :
    A.map (AlgHom.id K E) x = x := by
  rw [A.map_id]
  rfl

@[simp]
theorem map_comp_apply (A : GaloisModule K L) {E F G : IntermediateField K L}
    (f : E →ₐ[K] F) (g : F →ₐ[K] G) (x : A.obj E) :
    A.map (g.comp f) x = A.map g (A.map f x) := by
  rw [A.map_comp]
  rfl

def autMap (A : GaloisModule K L) (σ : Gal(L/K)) : A.obj ⊤ →+ A.obj ⊤ :=
  (A.map (IntermediateField.topAut σ).toAlgHom).hom

@[simp]
theorem autMap_apply (A : GaloisModule K L) (σ : Gal(L/K)) (x : A.obj ⊤) :
    A.autMap σ x = A.map (IntermediateField.topAut σ).toAlgHom x := rfl

def fixedSubgroup (A : GaloisModule K L) (H : Subgroup Gal(L/K)) : AddSubgroup (A.obj ⊤) where
  carrier := {x | ∀ σ : Gal(L/K), σ ∈ H → A.autMap σ x = x}
  zero_mem' := by
    intro σ hσ
    exact map_zero _
  add_mem' := by
    intro x y hx hy σ hσ
    exact (map_add (A.autMap σ) x y).trans (congrArg₂ (· + ·) (hx σ hσ) (hy σ hσ))
  neg_mem' := by
    intro x hx σ hσ
    rw [map_neg, hx σ hσ]

@[simp]
theorem mem_fixedSubgroup (A : GaloisModule K L) (H : Subgroup Gal(L/K)) (x : A.obj ⊤) :
    x ∈ A.fixedSubgroup H ↔ ∀ σ : Gal(L/K), σ ∈ H → A.autMap σ x = x := Iff.rfl

def inclusionMap (A : GaloisModule K L) (H : Subgroup Gal(L/K)) :
    A.obj (IntermediateField.fixedField H) ⟶ A.obj ⊤ :=
  A.map (IntermediateField.inclusion (le_top : IntermediateField.fixedField H ≤ ⊤))

def descentMap (A : GaloisModule K L) (H : Subgroup Gal(L/K)) :
    A.obj (IntermediateField.fixedField H) →+ A.fixedSubgroup H :=
  AddMonoidHom.codRestrict (A.inclusionMap H).hom (A.fixedSubgroup H) fun x => by
    intro σ hσ
    change A.map (IntermediateField.topAut σ).toAlgHom
      (A.map (IntermediateField.inclusion le_top) x) = A.map (IntermediateField.inclusion le_top) x
    have he : (IntermediateField.topAut σ).toAlgHom.comp
        (IntermediateField.inclusion (le_top : IntermediateField.fixedField H ≤ ⊤)) =
        IntermediateField.inclusion le_top := by
      ext y
      change σ (y : L) = (y : L)
      exact (IntermediateField.mem_fixedField_iff H _).mp y.property σ hσ
    rw [← A.map_comp_apply, he]

@[simp]
theorem descentMap_apply (A : GaloisModule K L) (H : Subgroup Gal(L/K))
    (x : A.obj (IntermediateField.fixedField H)) :
    (A.descentMap H x : A.obj ⊤) = A.inclusionMap H x := rfl

end GaloisModule
