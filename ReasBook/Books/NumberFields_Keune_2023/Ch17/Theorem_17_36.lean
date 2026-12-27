/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_33
public import NumberFields_Keune_2023.Ch17.Proposition_17_34
public import NumberFields_Keune_2023.Ch17.Notation_17_16_Quotient
public import NumberFields_Keune_2023.Ch17.Notation_17_23_Quotient
public import NumberFields_Keune_2023.Ch17.Theorem_17_111_UpperRamification
public import NumberFields_Keune_2023.Ch17.Definition_17_35
public import NumberFields_Keune_2023.Ch17.Notation_17_28
public import NumberFields_Keune_2023.Ch17.Definition_17_25
public import NumberFields_Keune_2023.Ch17.Notation_17_1
public import Mathlib.RingTheory.Valuation.Extension

/-! # Theorem 17.11 · Keune, *Number Fields* -/

@[expose] public section

universe u

namespace NumberField

namespace Ramification

variable {G : Type u} [Group G]

theorem ramificationQuotient_upperRamification_eq (H : Subgroup G) [H.Normal]
    (V : ℤ → Subgroup G) (V' : ℤ → Subgroup (G ⧸ H)) (ψG ψH ψG' : ℤ → ℤ)
    (hsub : ∀ y, V' y = ramificationQuotient H V (ψH y)) (hψ : ∀ x, ψG x = ψH (ψG' x))
    (x : ℤ) :
    upperRamification V' ψG' x = ramificationQuotient H V (ψG x) := by
  unfold upperRamification
  rw [hsub, hψ]

theorem map_ramificationQuotient_eq_upperRamification (H : Subgroup G) [H.Normal]
    (V : ℤ → Subgroup G) (V' : ℤ → Subgroup (G ⧸ H)) (ψG ψH ψG' : ℤ → ℤ)
    (hsub : ∀ y, V' y = ramificationQuotient H V (ψH y)) (hψ : ∀ x, ψG x = ψH (ψG' x))
    (x : ℤ) :
    Subgroup.map (QuotientGroup.mk' H) (V (ψG x)) = upperRamification V' ψG' x := by
  unfold upperRamification
  rw [hsub, hψ]
  rfl

theorem mem_ramificationQuotient_upperRamification_iff (H : Subgroup G) [H.Normal]
    (V : ℤ → Subgroup G) (V' : ℤ → Subgroup (G ⧸ H)) (ψG ψH ψG' : ℤ → ℤ)
    (hsub : ∀ y, V' y = ramificationQuotient H V (ψH y)) (hψ : ∀ x, ψG x = ψH (ψG' x))
    (x : ℤ) (σ : G) :
    QuotientGroup.mk' H σ ∈ upperRamification V' ψG' x ↔ σ ∈ V (ψG x) ⊔ H := by
  unfold upperRamification
  rw [hsub, hψ]
  change σ ∈ Subgroup.comap (QuotientGroup.mk' H) (Subgroup.map (QuotientGroup.mk' H) (V (ψH (ψG' x)))) ↔ σ ∈ V (ψH (ψG' x)) ⊔ H
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']

/-- Original real-indexed form of the upper-ramification quotient law. -/
theorem map_upperRamificationGroup_eq
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsGalois F E] [LocalField.IsGaloisCharZeroExtension F E]
    (H : Subgroup Gal(E/F)) [H.Normal] [ValuativeRel (IntermediateField.fixedField H)]
    [(ValuativeRel.valuation (IntermediateField.fixedField H)).HasExtension (ValuativeRel.valuation E)]
    [FiniteDimensional F (IntermediateField.fixedField H)] (x : ℝ) :
    let E' := IntermediateField.fixedField H
    let ψG := psi (herbrandPhiHomeomorph F E)
    let ψG' := psi (herbrandPhiHomeomorph F E')
    Subgroup.map (IsGalois.normalAutEquivQuotient H).toMonoidHom
      (ramificationQuotientAt H (ramificationGroupAt F E) (ψG x)) =
        upperRamificationGroup F E' ψG' x := by
  letI := _root_.LocalField.IsGaloisCharZeroExtension.isLocalField_base (F:=F) (E:=E)
  letI := _root_.LocalField.IsGaloisCharZeroExtension.isLocalField_total (F:=F) (E:=E)
  obtain ⟨t,ht⟩ := Restriction.intermediate_local F E (IntermediateField.fixedField H)
  letI := t
  letI := ht
  letI : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E) :=
    _root_.LocalField.NFArtin.automatic
  letI : (ValuativeRel.valuation F).HasExtension
    (ValuativeRel.valuation (IntermediateField.fixedField H)) :=
    _root_.LocalField.NFArtin.automatic
  have ord (A B : Type u) [Field A] [Field B] [Algebra A B] [ValuativeRel A]
      [ValuativeRel B] [h : (ValuativeRel.valuation A).HasExtension (ValuativeRel.valuation B)] :
      ValuativeExtension A B := by
    constructor
    intro a b
    rw [Valuation.Compatible.vle_iff_le (v:=ValuativeRel.valuation B)]
    exact (Restriction.restrict_relation h a b).symm
  let M := IntermediateField.fixedField H
  letI := ord F E
  letI := ord F M
  letI := ord M E
  have hd := NumberFieldText.Ch17.decompositionSubgroup_local_integer_eq_top F E
  have hd' := NumberFieldText.Ch17.decompositionSubgroup_local_integer_eq_top F M
  dsimp only
  rw [psi_comp_herbrandPhi F E H hd' x]
  exact (NumberFieldText.Ch17.lower_ramification_quotient_via_inverse_herbrand F E H hd hd'
    (psi (herbrandPhiHomeomorph F M) x)).symm

noncomputable def upperRamificationQuotientEquiv
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsGalois F E] [LocalField.IsGaloisCharZeroExtension F E]
    (H : Subgroup Gal(E/F)) [H.Normal] [ValuativeRel (IntermediateField.fixedField H)]
    [(ValuativeRel.valuation (IntermediateField.fixedField H)).HasExtension (ValuativeRel.valuation E)]
    [FiniteDimensional F (IntermediateField.fixedField H)] (x : ℝ) :
    ramificationQuotientAt H (ramificationGroupAt F E)
      (psi (herbrandPhiHomeomorph F E) x) ≃*
      upperRamificationGroup F (IntermediateField.fixedField H)
        (psi (herbrandPhiHomeomorph F (IntermediateField.fixedField H))) x :=
  (Subgroup.equivMapOfInjective _ (IsGalois.normalAutEquivQuotient H).toMonoidHom
    (IsGalois.normalAutEquivQuotient H).injective).trans
      (MulEquiv.subgroupCongr (map_upperRamificationGroup_eq F E H x))

/-- The isomorphism acts on classes by Galois restriction. -/
theorem upperRamificationQuotientEquiv_apply
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsGalois F E] [LocalField.IsGaloisCharZeroExtension F E]
    (H : Subgroup Gal(E/F)) [H.Normal] [ValuativeRel (IntermediateField.fixedField H)]
    [(ValuativeRel.valuation (IntermediateField.fixedField H)).HasExtension (ValuativeRel.valuation E)]
    [FiniteDimensional F (IntermediateField.fixedField H)] (x : ℝ)
    (z : ramificationQuotientAt H (ramificationGroupAt F E)
      (psi (herbrandPhiHomeomorph F E) x)) :
    (upperRamificationQuotientEquiv F E H x z : Gal((IntermediateField.fixedField H)/F)) =
      IsGalois.normalAutEquivQuotient H z.val := rfl

end Ramification

end NumberField
