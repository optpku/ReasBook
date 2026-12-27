/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_UnitFiltration
public import NumberFields_Keune_2023.Ch20.Remark_20_77_LocalReciprocity
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

@[expose] public section

noncomputable section

universe u

namespace LocalField

namespace ArtinMap

variable {F E : Type u} [Field F] [ValuativeRel F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsAbelianGalois F E]

def unitFiltrationImage (ϑ : ArtinMap F E) (i : ℤ) : Subgroup Gal(E/F) :=
  (NumberField.Ramification.unitFiltration
    (ValuativeRel.valuation F).valuationSubring i).map ϑ.toFun

/-- Defining formula of the Artin image: `W_F ^ (i)(E)` is the image of the higher unit group
`U_F ^ (i)` of `F` under the local reciprocity map `ϑ_F ^ (E)`, i.e. the image subgroup of
`NumberField.Ramification.unitFiltration 𝒪_F i` under `ϑ.toFun`. -/
theorem unitFiltrationImage_def (ϑ : ArtinMap F E) (i : ℤ) :
    ϑ.unitFiltrationImage i =
      (NumberField.Ramification.unitFiltration
        (ValuativeRel.valuation F).valuationSubring i).map ϑ.toFun := by
  rfl

/-- Membership in the Artin image: a Galois automorphism `σ` lies in `W_F ^ (i)(E)` if and only if
it is the image `ϑ_F ^ (E)(x)` of a unit `x ∈ U_F ^ (i)`. -/
theorem mem_unitFiltrationImage_iff (ϑ : ArtinMap F E) (i : ℤ) (σ : Gal(E/F)) :
    σ ∈ ϑ.unitFiltrationImage i ↔
      ∃ x ∈ NumberField.Ramification.unitFiltration
        (ValuativeRel.valuation F).valuationSubring i, ϑ.toFun x = σ := by
  rfl

theorem unitFiltrationImage_antitone (ϑ : ArtinMap F E) : Antitone ϑ.unitFiltrationImage := by
  intro i j h
  exact Subgroup.map_mono (NumberField.Ramification.unitFiltration_antitone _ h)

theorem unitFiltrationImage_neg_one (ϑ : ArtinMap F E) : ϑ.unitFiltrationImage (-1) = ⊤ := by
  rw [unitFiltrationImage_def, NumberField.Ramification.unitFiltration_neg_one,
    Subgroup.map_top_of_surjective _ ϑ.isSurjective]

theorem unitFiltrationImage_eq_map_normGroupSup (ϑ : ArtinMap F E) (i : ℤ) :
    (Algebra.normGroup F E ⊔
        NumberField.Ramification.unitFiltration
          (ValuativeRel.valuation F).valuationSubring i).map ϑ.toFun =
      ϑ.unitFiltrationImage i := by
  have hn : (Algebra.normGroup F E).map ϑ.toFun = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact ϑ.norm_le_ker hx
  rw [Subgroup.map_sup, hn, bot_sup_eq]
  rfl

end ArtinMap

end LocalField
