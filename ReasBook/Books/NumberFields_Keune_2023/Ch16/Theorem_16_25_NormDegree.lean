/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_ResidueTower
public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Automatic

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArithmetic
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open NFArtin
local notation "κ[" K "]" => IsLocalRing.ResidueField (Valuation.valuationSubring (ValuativeRel.valuation K))
local notation "𝒪[" K "]" => Valuation.valuationSubring (ValuativeRel.valuation K)
local notation "q[" K "]" => Nat.card κ[K]
local notation "𝓝[" K "," L "]" => Units.map (Algebra.norm K : L →* K)
variable {F : Type u} {E : Type v} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(v₀ F).HasExtension (v₀ E)]

set_option maxHeartbeats 2000000 in
lemma norm_separable [Algebra.IsSeparable F E] (x : Eˣ) :
    valuation F (𝓝[F,E] x) = (finrank κ[F] κ[E] : ℤ) * valuation E x := by
  let C := AlgebraicClosure E
  letI : Algebra.IsAlgebraic F C := .trans F E C
  let L := normalClosure F E C
  letI : FiniteDimensional F L := normalClosure.is_finiteDimensional F E C
  letI : FiniteDimensional E L := .right F E L
  letI : Algebra.IsSeparable F L :=
    (le_separableClosure_iff F C L).mp (normalClosure_le_iff.mpr fun i => by
      letI : Algebra.IsSeparable F i.fieldRange :=
        AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField i)
      exact le_separableClosure F C i.fieldRange)
  letI : IsGalois F L := {}
  letI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  obtain ⟨v,t,hl,hv⟩ := NFArtin.extend F L
  letI : (v₀ E).HasExtension (v₀ L) := automatic
  exact norm_via_tower (L := L) x

lemma val_div (x y : Fˣ) : valuation F (x/y) = valuation F x - valuation F y := by
  have h := congrArg (valuation F) (div_mul_cancel x y)
  rw [valuation_mul] at h
  exact eq_sub_of_add_eq h

set_option maxHeartbeats 2000000 in
lemma norm_iff_dvd [IsGalois F E] (h : IsUnramified F E) (x : Fˣ) :
    x ∈ Algebra.normGroup F E ↔ (finrank F E : ℤ) ∣ valuation F x := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [NFUnitNorm.norm_valuation, unramified_iff.mp h]
    exact dvd_mul_right _ _
  · rintro ⟨t,ht⟩
    obtain ⟨π,hπ⟩ := uniformizer E
    have hm : x / 𝓝[F,E] (π ^ t) ∈ Algebra.normGroup F E := by
      apply NFUnitNorm.units_le h
      apply (valuation_eq_zero_iff F _).mp
      rw [val_div,NFUnitNorm.norm_valuation,unramified_iff.mp h,valuation_zpow,hπ,mul_one,ht,sub_self]
    exact (div_mul_cancel x (𝓝[F,E] (π ^ t))) ▸
      (Algebra.normGroup F E).mul_mem hm ⟨π ^ t, rfl⟩

end LocalField.NFArithmetic
