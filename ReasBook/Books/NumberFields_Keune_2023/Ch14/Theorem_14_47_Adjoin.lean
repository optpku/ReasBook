/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Compositum

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IntermediateField
variable {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]

set_option maxHeartbeats 2000000 in
lemma joined (K L : Type u) [Field K] [Field L] [Algebra K L]
    {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] (x : Ω) :
    K⟮x⟯ ⊔ (IsScalarTower.toAlgHom K L Ω).fieldRange = (L⟮x⟯).restrictScalars K := by
  let B := (IsScalarTower.toAlgHom K L Ω).fieldRange
  let S := K⟮x⟯ ⊔ B
  have hb : ∀ a : L, algebraMap L Ω a ∈ S :=
    fun a => (show B ≤ S from le_sup_right) ⟨a,rfl⟩
  let D : IntermediateField L Ω := { S.toSubfield with algebraMap_mem' := hb }
  apply le_antisymm
  · refine sup_le (adjoin_simple_le_iff.mpr (mem_adjoin_simple_self L x)) ?_
    rintro _ ⟨a,rfl⟩
    exact (L⟮x⟯).algebraMap_mem a
  · have h : L⟮x⟯ ≤ D := adjoin_simple_le_iff.mpr
      ((show K⟮x⟯ ≤ S from le_sup_left) (mem_adjoin_simple_self K x))
    exact fun _ hy => h hy

set_option maxHeartbeats 2000000 in
lemma inside (K L : Type u) [Field K] [Field L] [Algebra K L]
    {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    (x : Ω) (hb : K⟮x⟯ ⊓ (IsScalarTower.toAlgHom K L Ω).fieldRange = ⊥) :
    let V := L⟮x⟯
    let y : V := ⟨x,mem_adjoin_simple_self L x⟩
    let B := (IsScalarTower.toAlgHom K L V).fieldRange
    K⟮y⟯ ⊔ B = ⊤ ∧ K⟮y⟯ ⊓ B = ⊥ := by
  intro V y B
  let f := V.val.restrictScalars K
  have ha : (K⟮y⟯).map f = K⟮x⟯ := by rw [adjoin_map,Set.image_singleton]; rfl
  have he : B.map f = (IsScalarTower.toAlgHom K L Ω).fieldRange := by
    unfold B
    rw [AlgHom.map_fieldRange]
    have h : f.comp (IsScalarTower.toAlgHom K L V) = IsScalarTower.toAlgHom K L Ω := by
      ext a
      exact (IsScalarTower.algebraMap_apply L V Ω a).symm
    rw [h]
  constructor
  · apply IntermediateField.map_injective f
    rw [IntermediateField.map_sup,ha,he,joined,← AlgHom.fieldRange_eq_map]
    ext a
    change a ∈ V ↔ ∃ b : V, (b : Ω) = a
    exact ⟨fun h => ⟨⟨a,h⟩,rfl⟩,by rintro ⟨b,rfl⟩;exact b.property⟩
  · apply IntermediateField.map_injective f
    rw [IntermediateField.map_inf,ha,he,IntermediateField.map_bot,hb]
end NumberField.NFReciprocity
