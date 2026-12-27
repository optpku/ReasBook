/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Remark_7_81
public import NumberFields_Keune_2023.Ch9.Proposition_9_17_Gauss
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public noncomputable section
open scoped NumberField Pointwise
open IsCyclotomicExtension.Rat
namespace NFChars
set_option backward.isDefEq.respectTransparency false
variable {L : Type*} [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] (F : IntermediateField ℚ L) [IsGalois ℚ F]

lemma restrict_I :
    (Q.inertia Gal(L/ℚ)).map (AlgEquiv.restrictNormalHom F) =
      (Q.under (𝓞 F)).inertia Gal(F/ℚ) := by
  apply Ideal.inertia_map_restrictNormalHom (R := ℤ) Q F (𝓞 F)
  · intro σ x; apply Subtype.ext; exact (algebraMap_galRestrict_apply ℤ σ x).symm
  · intro σ x; apply Subtype.ext; exact (algebraMap_galRestrict_apply ℤ σ x).symm
  · intro σ s
    apply Subtype.ext
    exact AlgEquiv.restrictNormalHom_apply F σ s.val

set_option maxHeartbeats 1100000 in
lemma restrict_Z :
    (MulAction.stabilizer Gal(L/ℚ) Q).map (AlgEquiv.restrictNormalHom F) =
      MulAction.stabilizer Gal(F/ℚ) (Q.under (𝓞 F)) := by
  apply Ideal.stabilizer_map_restrictNormalHom (R := ℤ) Q F (𝓞 F)
  · intro σ x; apply Subtype.ext; exact (algebraMap_galRestrict_apply ℤ σ x).symm
  · intro σ x; apply Subtype.ext; exact (algebraMap_galRestrict_apply ℤ σ x).symm
  · intro σ s
    apply Subtype.ext
    exact AlgEquiv.restrictNormalHom_apply F σ s.val

variable (N : ℕ) [NeZero N] [IsCyclotomicExtension {N} ℚ L]
lemma fixed_char (H : Subgroup Gal(L/ℚ)) (χ : DirichletCharacter ℂ N) :
    χ ∈ intermediateFieldEquivSubgroupChar N L ℂ (IntermediateField.fixedField H) ↔
      H ≤ (χ.toUnitHom.comp (galEquivZMod N L).toMonoidHom).ker := by
  rw [mem_intermediateFieldEquivSubgroupChar_iff, IntermediateField.fixingSubgroup_fixedField]
  simp only [SetLike.le_def, MonoidHom.mem_ker, MonoidHom.comp_apply, Units.ext_iff,
    MulEquiv.coe_toMonoidHom, MulChar.coe_toUnitHom, Units.val_one]

set_option maxHeartbeats 1100000 in
lemma pullback_char (H : Subgroup Gal(L/ℚ)) (χ : DirichletCharacter ℂ N) :
    χ ∈ intermediateFieldEquivSubgroupChar N L ℂ (IntermediateField.fixedField
      ((H.map (AlgEquiv.restrictNormalHom F)).comap (AlgEquiv.restrictNormalHom F))) ↔
    χ ∈ intermediateFieldEquivSubgroupChar N L ℂ F ∧
      χ ∈ intermediateFieldEquivSubgroupChar N L ℂ (IntermediateField.fixedField H) := by
  rw [fixed_char, Subgroup.comap_map_eq, F.restrictNormalHom_ker, sup_le_iff, and_comm,
    ← fixed_char, ← fixed_char, IsGalois.fixedField_fixingSubgroup]
end NFChars
