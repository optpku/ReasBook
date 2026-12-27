/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Units
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_NormDegree
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_LocalIndex

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormSteps
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]
open Restriction
local notation "U[" K "]" => unitFiltration O[K]
local notation "N[" A "," B "]" => normUnitFiltration A B O[B]
local notation "k[" K "]" => ResidueField O[K]

open _root_.LocalField _root_.LocalField.NFArtin Module
local notation "ν" => _root_.LocalField.valuation
local notation "normˣ" => Units.map (Algebra.norm F : E →* F)

lemma ef :
    Nat.card (ramificationFiltration F E 0) * finrank k[F] k[E] = finrank F E := by
  letI := field_dvr F
  letI := field_dvr E
  letI := integral_torsionFree F E
  letI := NumberField.LocalField.moduleFinite_canonical_integer (F:=F) (E:=E)
  rw [← inertia_order F E, Ideal.ramificationIdx'_eq_ramificationIdx P[F] P[E]
    (IsDiscreteValuationRing.not_a_field O[F])]
  exact NFLift.ef O[F] O[E] F E

set_option maxHeartbeats 1500000 in
lemma norm_zero : N[F,E] 0 = Algebra.normGroup F E ⊓ U[F] 0 := by
  have hne : (finrank k[F] k[E] : ℤ) ≠ 0 := by
    have h := ef F E
    have hp : finrank F E ≠ 0 := finrank_pos.ne'
    exact_mod_cast (show finrank k[F] k[E] ≠ 0 from fun hz =>
      hp (h.symm.trans (by rw [hz,mul_zero])))
  have hiff (x : Eˣ) : normˣ x ∈ U[F] 0 ↔ x ∈ U[E] 0 := by
    rw [unit_at_zero,unit_at_zero,← valuation_eq_zero_iff,← valuation_eq_zero_iff,
      NFUnitNorm.norm_valuation,mul_eq_zero,or_iff_right hne]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,rfl⟩,(hiff y).mpr hy⟩
  · rintro ⟨⟨y,rfl⟩,hy⟩
    exact ⟨y,(hiff y).mp hy,rfl⟩

lemma norm_all : N[F,E] (-1) = Algebra.normGroup F E := by
  rw [normUnitFiltration,unitFiltration_neg_one]
  ext x
  constructor
  · rintro ⟨y,_,rfl⟩
    exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,trivial,rfl⟩

set_option maxHeartbeats 1500000 in
lemma top_of_total (he : Nat.card (ramificationFiltration F E 0) = finrank F E) :
    U[F] 0 ⊔ N[F,E] (-1) = ⊤ := by
  have h := ef F E
  rw [he] at h
  have h1 := Nat.eq_of_mul_eq_mul_left (show 0 < finrank F E from finrank_pos) (h.trans (Nat.mul_one _).symm)
  rw [norm_all,unit_at_zero]
  obtain ⟨π,hπ⟩ := uniformizer E
  refine top_unique fun x _ => ?_
  let y := π ^ (ν F x)
  have hm : x / (normˣ y) ∈ O[F].unitGroup := by
    rw [← valuation_eq_zero_iff, NFArithmetic.val_div, NFUnitNorm.norm_valuation,h1]
    simp [y,valuation_zpow,hπ]
  exact (div_mul_cancel x (normˣ y)) ▸
    (O[F].unitGroup ⊔ Algebra.normGroup F E).mul_mem (Subgroup.mem_sup_left hm)
      (Subgroup.mem_sup_right ⟨y,rfl⟩)

lemma zero_of_unramified (he : Nat.card (ramificationFiltration F E 0) = 1) :
    U[F] 0 ≤ N[F,E] 0 := by
  rw [norm_zero,unit_at_zero]
  refine le_inf (NFUnitNorm.units_le (unramified_iff.mpr ?_)) le_rfl
  simpa only [he,one_mul] using ef F E

set_option maxHeartbeats 1500000 in
lemma boundary_index [IsCyclic Gal(E/F)] :
    (U[F] 0 ⊔ N[F,E] (-1)).relIndex (U[F] (-1)) ≤ finrank F E ∧
    (U[F] 1 ⊔ N[F,E] 0).relIndex (U[F] 0) ≤ finrank F E := by
  have he : (Algebra.normGroup F E).index = finrank F E :=
    (NumberField.NFHasse.local_index (F:=F) (E:=E)).trans (IsGalois.card_aut_eq_finrank F E)
  rw [norm_all,unitFiltration_neg_one,Subgroup.relIndex_top_right,norm_zero]
  refine ⟨Nat.le_of_dvd finrank_pos ?_,Nat.le_of_dvd finrank_pos ?_⟩
  · rw [← he]
    exact Subgroup.index_dvd_of_le le_sup_right
  · rw [← he]
    apply dvd_trans (Subgroup.relIndex_dvd_of_le_left _ le_sup_right)
    rw [Subgroup.inf_relIndex_right]
    exact Subgroup.relIndex_dvd_index_of_normal _ _

end NumberField.Ramification.NormSteps
