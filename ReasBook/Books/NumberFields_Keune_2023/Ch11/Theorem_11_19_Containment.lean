/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Fields
public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Restriction

@[expose] public noncomputable section
open scoped WithZero
open IsLocalRing IsDedekindDomain Module
namespace NFLift
set_option backward.isDefEq.respectTransparency false
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
    (v : Valuation F ℤᵐ⁰) (u : Valuation E ℤᵐ⁰)

set_option maxHeartbeats 1400000 in
lemma complete [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [v.Compatible] : IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv v (ValuativeRel.valuation F))]
  exact inferInstanceAs (IsAdicComplete (maximalIdeal (ValuativeRel.valuation F).integer)
    (ValuativeRel.valuation F).integer)

lemma restrict [v.HasExtension u] (K : IntermediateField F E) :
    v.HasExtension (u.comap (algebraMap K E)) ∧ (u.comap (algebraMap K E)).HasExtension u := by
  constructor
  · constructor
    intro x y
    simpa only [Valuation.comap_apply,← IsScalarTower.algebraMap_apply F K E] using
      (Valuation.HasExtension.val_map_le_iff v u x y).symm
  · exact ⟨Valuation.IsEquiv.refl⟩

set_option maxHeartbeats 1400000 in
lemma maximal [v.HasExtension u] [IsDiscreteValuationRing v.valuationSubring]
    [Module.Finite v.valuationSubring u.valuationSubring]
    [IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring]
    [Finite (ResidueField u.valuationSubring)]
    (hv : Function.Surjective v) (U : IntermediateField F E)
    [IsCyclotomicExtension {Nat.card (ResidueField u.valuationSubring)-1} F U]
    (K : IntermediateField F E) (t : Valuation K ℤᵐ⁰)
    (ht : Function.Surjective t) (hx : ∀ x : F, t (algebraMap F K x) = v x) : K ≤ U := by
  let w := u.comap (algebraMap K E)
  let A := v.valuationSubring
  let B := w.valuationSubring
  let C := u.valuationSubring
  haveI : v.HasExtension w := (restrict v u K).1
  haveI : w.HasExtension u := (restrict v u K).2
  haveI := dvr v w hv
  haveI := (finite_sub v w u).1
  haveI : Module.IsTorsionFree A B := inferInstanceAs (Module.IsTorsionFree v.integer w.integer)
  haveI : IsFractionRing B K := inferInstanceAs (IsFractionRing w.integer K)
  haveI : Finite (ResidueField B) := Finite.of_injective _
    (algebraMap (ResidueField B) (ResidueField C)).injective
  haveI : NeZero (Nat.card (ResidueField B) - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)⟩
  haveI : NeZero (Nat.card (ResidueField C) - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)⟩
  obtain ⟨x,hx',hg⟩ := integral_generator A B (unram v w hv t ht hx)
  haveI := field_gen K A B hx' hg
  exact IntermediateField.isCyclotomicExtension_le_of_dvd F E _ _ K U
    (card_dvd (ResidueField B) (ResidueField C))
end NFLift
