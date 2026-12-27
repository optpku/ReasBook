/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Theorem_17_36_Chain
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_UnitFiltration

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormTower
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

local notation "V[" A "," B "]" => ramificationFiltration A B
local notation "φ[" A "," B "]" => herbrandPhi A B
local notation "𝓝[" A "," B "]" => Units.map (Algebra.norm A : B →* A)

lemma at_integer (s : ℤ) (hs : -1 ≤ s) :
    ramificationGroupAt F E (s:ℝ) = V[F,E] s := by
  unfold ramificationGroupAt
  split
  · next h =>
      have : s ≤ -1 := by exact_mod_cast h
      rw [show s = -1 by omega, start F E]
  · rw [Int.ceil_intCast]

set_option maxHeartbeats 1500000 in
lemma phi_increment (s : ℤ) (hs : -1 ≤ s) :
    φ[F,E] ((s:ℝ)+1) ≤ φ[F,E] (s:ℝ) + 1 := by
  by_cases hn : s = -1
  · subst s
    rw [Int.cast_neg,Int.cast_one,neg_add_cancel,phi_zero,herbrandPhi_neg_one]
    norm_num
  lift s to ℕ using (show 0 ≤ s by omega)
  rw [Int.cast_natCast,herbrandPhi_natCast,herbrandPhi_of_mem_Icc F E s _
    ⟨by linarith,le_rfl⟩,add_sub_cancel_left,one_mul,add_div]
  apply add_le_add_right
  have hp : (0:ℝ) < Nat.card (V[F,E] 0) := by exact_mod_cast (Nat.card_pos (α:=V[F,E] 0))
  rw [div_le_one hp]
  exact_mod_cast Subgroup.card_le_of_le
    (ramificationFiltration_antitone F E (show (0:ℤ) ≤ (s:ℤ)+1 by omega))

lemma at_successor (x : ℝ) (j : ℤ) (hj : -1 ≤ j)
    (hx : (j : ℝ) < x) (hx' : x ≤ (j : ℝ) + 1) :
    ramificationGroupAt F E x = V[F,E] (j+1) := by
  have hx0 : -1 < x := lt_of_le_of_lt (by exact_mod_cast hj) hx
  have hceil : ⌈x⌉ = j + 1 := Int.ceil_eq_iff.mpr (by push_cast; exact ⟨by linarith,hx'⟩)
  rw [ramificationGroupAt,if_neg (not_le.mpr hx0),hceil]

end NumberField.Ramification.NormTower
