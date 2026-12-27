/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Proposition_11_24
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.RamificationInertia.Basic

@[expose] public noncomputable section
open scoped WithZero
open IsLocalRing IsDedekindDomain Module
namespace NFLift
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 950000 in
lemma normalized {F : Type*} [Field F] (v w : Valuation F ℤᵐ⁰)
    (h : v.IsEquiv w) (hv : Function.Surjective v) (hw : Function.Surjective w) : v = w := by
  have h1 : (1 : ℤᵐ⁰) < WithZero.exp (1:ℤ) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; decide
  have hl {z : ℤᵐ⁰} (hz : 1 < z) : WithZero.exp (1:ℤ) ≤ z := by
    have hn := (lt_trans zero_lt_one hz).ne'
    rw [← WithZero.exp_log hn, WithZero.exp_le_exp]
    rw [← WithZero.exp_zero, ← WithZero.exp_log hn, WithZero.exp_lt_exp] at hz
    omega
  obtain ⟨π,hπ⟩ := hv (WithZero.exp 1)
  obtain ⟨ρ,hρ⟩ := hw (WithZero.exp 1)
  have hπ' : w π = WithZero.exp 1 := by
    have a : v 1 < v π := by rw [map_one,hπ]; exact h1
    have b : w 1 < w ρ := by rw [map_one,hρ]; exact h1
    have c := Valuation.isEquiv_iff_val_lt_val.mp h |>.mp a
    have d := Valuation.isEquiv_iff_val_lt_val.mp h |>.mpr b
    rw [map_one] at c d
    exact le_antisymm ((h π ρ).mp (hπ.le.trans (hl d)) |>.trans hρ.le) (hl c)
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have hz : v x ≠ 0 := by simp [hx]
  have he : v (π ^ WithZero.log (v x)) = v x := by
    rw [map_zpow₀,hπ,← WithZero.exp_zsmul,smul_eq_mul,mul_one,WithZero.exp_log hz]
  have he' : w (π ^ WithZero.log (v x)) = v x := by
    rw [map_zpow₀,hπ',← WithZero.exp_zsmul,smul_eq_mul,mul_one,WithZero.exp_log hz]
  exact he'.symm.trans (le_antisymm ((h _ _).mp he.le) ((h _ _).mp he.ge))

set_option maxHeartbeats 950000 in
lemma canonical {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)
    [IsDiscreteValuationRing v.valuationSubring] (hv : Function.Surjective v) :
    (IsDiscreteValuationRing.maximalIdeal v.valuationSubring).valuation F = v := by
  refine normalized _ _ (Valuation.isEquiv_iff_val_le_one.mpr ?_)
    (IsDedekindDomain.HeightOneSpectrum.valuation_surjective _ _) hv
  intro x
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx
    exact y.property
  · intro hx
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ (⟨x,hx⟩ : v.valuationSubring)
end NFLift
