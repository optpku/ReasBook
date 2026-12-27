/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Integral
public import Mathlib.GroupTheory.Index

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormSteps
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

open Restriction
local notation "U[" K "]" => unitFiltration O[K]
local notation "N[" A "," B "]" => normUnitFiltration A B O[B]
local notation "k[" K "]" => ResidueField O[K]

section
variable {K : Type u} [Field K] [ValuativeRel K] {a b : O[K]}

lemma unit_at_zero (K : Type u) [Field K] [ValuativeRel K] :
    U[K] 0 = O[K].unitGroup := by
  rw [unitFiltration_of_nonneg _ (le_refl _)]
  exact O[K].higherPrincipalUnitGroup_zero

lemma mem_level (s : ℕ) (x : Kˣ) : x ∈ U[K] (s:ℤ) ↔
    x ∈ O[K].unitGroup ∧ ∃ a ∈ P[K]^s, (x:K) = 1 + (a:K) := by
  rw [unitFiltration_of_nonneg _ (Int.natCast_nonneg _),Int.toNat_natCast]
  rfl

lemma principal_isUnit {s : ℕ} (hs : 0 < s) (ha : a ∈ P[K] ^ s) : IsUnit (1 + a) := by
  rw [← residue_ne_zero_iff_isUnit,map_add,map_one,
    (residue_eq_zero_iff _).mpr (Ideal.pow_le_self (by omega) ha),add_zero]
  exact one_ne_zero

def liftUnit (a : O[K]) (ha : IsUnit a) : Kˣ := (O[K].unitGroupMulEquiv.symm ha.unit).val

lemma lift_mem (a : O[K]) (ha : IsUnit a) : liftUnit a ha ∈ O[K].unitGroup :=
  (O[K].unitGroupMulEquiv.symm ha.unit).property

lemma principal_mem {s : ℕ} (hs : 0 < s) (ha : a ∈ P[K] ^ s) :
    liftUnit (1+a) (principal_isUnit hs ha) ∈ U[K] s :=
  (mem_level _ _).mpr ⟨lift_mem _ _,a,ha,rfl⟩

set_option maxHeartbeats 1500000 in
lemma unit_difference (s : ℕ) (x y : Kˣ) (hx : x ∈ O[K].unitGroup)
    (hy : y ∈ O[K].unitGroup) (ha : (a : K) = x) (hb : (b : K) = y) (h : a - b ∈ P[K] ^ s) :
    x/y ∈ U[K] (s:ℤ) := by
  let c := O[K].unitGroupMulEquiv (⟨y,hy⟩ : O[K].unitGroup)⁻¹
  refine (mem_level s _).mpr ⟨O[K].unitGroup.div_mem hx hy,
    (a-b) * (c:O[K]),Ideal.mul_mem_right _ _ h,?_⟩
  change ((x/y:Kˣ):K) = 1 + ((a:K)-(b:K)) * ((y⁻¹:Kˣ):K)
  rw [Units.val_div_eq_div_val,Units.val_inv_eq_inv_val,ha,hb,sub_mul,mul_inv_cancel₀ y.ne_zero,div_eq_mul_inv]
  ring

lemma unit_mod {G : Type*} [Group G] (q : Kˣ →* G) (s : ℕ)
    (h : U[K] (s : ℤ) ≤ q.ker) (ha : IsUnit a) (hb : IsUnit b) (he : a - b ∈ P[K] ^ s) :
    q (liftUnit a ha) = q (liftUnit b hb) := by
  have e := h (unit_difference s _ _ (lift_mem _ ha) (lift_mem _ hb) rfl rfl he)
  rw [MonoidHom.mem_ker,map_div,div_eq_one] at e
  exact e

end

end NumberField.Ramification.NormSteps
