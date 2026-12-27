/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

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

open ValuativeRel

lemma compare_map (x y : F) :
    algebraMap F E x ≤ᵥ algebraMap F E y ↔ x ≤ᵥ y := by
  rw [(v₀ E).vle_iff_le,(v₀ F).vle_iff_le]
  exact Valuation.HasExtension.val_map_le_iff _ _ _ _

set_option maxHeartbeats 2000000 in
lemma continuous_map : Continuous (algebraMap F E) := by
  letI := ValuativeRel.isRankLeOne_iff_mulArchimedean.mp
    (inferInstance : ValuativeRel.IsRankLeOne E)
  obtain ⟨γ,hγ,hγ'⟩ := IsNontrivial.exists_lt_one (R := F)
  obtain ⟨a,rfl⟩ := ValuativeRel.valuation_surjective γ
  have ha : v₀ E (algebraMap F E a) < 1 := by
    rw [← map_one (v₀ E),← map_one (algebraMap F E),
      Valuation.HasExtension.val_map_lt_iff (v₀ F) (v₀ E),map_one]
    exact hγ'
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ((IsValuativeTopology.hasBasis_nhds' x).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds' (algebraMap F E x))).mpr
  intro b hb
  let c := v₀ E (algebraMap F E a)
  have hc : c ≠ 0 := by
    have ha0 : a ≠ 0 := by intro h; simp [h] at hγ
    simp [c,ha0]
  have hi : 1 < c⁻¹ := (one_lt_inv₀ (zero_lt_iff.mpr hc)).mpr ha
  obtain ⟨k,hk⟩ := MulArchimedean.arch b⁻¹ hi
  let n := k+1
  have hn : c ^ n < b := by
    have h : b⁻¹ < (c⁻¹) ^ n :=
      hk.trans_lt (by rw [show n = k+1 from rfl,pow_succ]
                      exact lt_mul_of_one_lt_right
                        (zero_lt_iff.mpr (pow_ne_zero k (inv_ne_zero hc))) hi)
    rw [inv_pow] at h
    exact (inv_lt_inv₀ (zero_lt_iff.mpr hb) (zero_lt_iff.mpr (pow_ne_zero n hc))).mp h
  refine ⟨v₀ F (a ^ n), by rw [map_pow]; exact pow_ne_zero _ hγ.ne', ?_⟩
  intro y hy
  change v₀ E (algebraMap F E y - algebraMap F E x) < b
  rw [← map_sub]
  apply lt_trans ((Valuation.HasExtension.val_map_lt_iff (v₀ F) (v₀ E) (y-x) (a^n)).mpr hy)
  rw [map_pow,map_pow]
  exact hn

end LocalField.NFArithmetic
